import LastIterate
import Lean

/-! Audit-only program. With the fully loaded kernel environment, identify
owned declarations by their defining module (including private helpers).
Export separate edges from the type and the body, not source-text matches.
Do not add synthetic dependencies to any formal proof. -/

open Lean Elab Command

private def owner (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let mod ← env.header.moduleNames[idx]?
  guard (mod == `LastIterate || "LastIterate.".isPrefixOf mod.toString)
  return mod

private def nameList (a : Array Name) : Json :=
  toJson ((a.map Name.toString).qsort (· < ·))

private def kernelGraph : Term.TermElabM Unit := do
  let env := (← getEnv).setExporting false
  let owned := env.checked.get.constants.fold (init := #[]) fun acc n ci =>
    match owner env n with
    | none => acc
    | some m => acc.push (n, m, ci)
  let owned := owned.qsort (fun a b => Name.lt a.1 b.1)
  let mut rows : Array Json := #[]
  for (n, m, ci) in owned do
    if ci.isUnsafe || ci.isAxiom then throwError "Unsafe/axiomatic project constant: {n}"
    let body := ci.value? (allowOpaque := true)
    let kind := match ci with
      | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .opaqueInfo _ => "opaque"
      | .recInfo _ => "recursor" | .ctorInfo _ => "constructor" | .inductInfo _ => "inductive"
      | _ => "primitive"
    if ["theorem", "definition", "opaque"].contains kind && body.isNone then
      throwError "Missing kernel body: {n}"
    let axs ← collectAxioms n
    if !axs.all (#[`propext, `Classical.choice, `Quot.sound].contains ·) then
      throwError "Unapproved dependency in {n}: {axs}"
    let deps (e : Expr) := e.getUsedConstants.filter (fun d ↦ (owner env d).isSome)
    rows := rows.push <| Json.mkObj [
      ("name", toJson n.toString), ("module", toJson m.toString), ("kind", toJson kind),
      ("type", toJson (← Meta.ppExpr ci.type).pretty), ("type_prerequisites", nameList (deps ci.type)),
      ("body_prerequisites", nameList (body.map deps |>.getD #[])), ("axioms", nameList axs)]
  if rows.isEmpty then throwError "Empty project inventory"
  IO.println <| "KERNEL_GRAPH " ++ (Json.mkObj [("lean", toJson Lean.versionString),
    ("scope", toJson "Imported project constants; direct type/body references to other project constants; transitive axiom check per declaration."),
    ("declarations", toJson rows)]).compress

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
run_elab kernelGraph
