module
public import LastIterate.Exact.Coupling
public import LastIterate.Rotation.Exchange

/-! Exchange a designated coordinate of an IID stream and the extra
independent observation; no symmetry of the learning algorithm. -/
@[expose] public section
namespace LastIterate.Exact
open MeasureTheory Set Scalar.Chain
noncomputable section
variable {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ] {n : ℕ}

def swapSample (i : Fin n) (q : (Fin n → Z) × Z) :=
  (Function.update q.1 i q.2,q.1 i)

theorem swapSample_law (i : Fin n) :
    MeasurePreserving (swapSample i) ((law μ n).prod μ) ((law μ n).prod μ) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Z) (Fin.last n)).trans (MeasurableEquiv.prodComm ..)
  have he : MeasurePreserving e (law μ (n+1)) ((law μ n).prod μ) :=
    Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove ..)
  let τ := Equiv.swap i.castSucc (Fin.last n)
  let T (s : Fin (n+1) → Z) := fun j ↦ s (τ j)
  have hT : MeasurePreserving T (law μ (n+1)) (law μ (n+1)) := Rotation.permute_iid τ
  have hform (s : Fin (n+1) → Z) : e s=(fun j : Fin n ↦ s j.castSucc,s (Fin.last n)) := by
    ext <;> simp [e] <;> rfl
  have hcomm (s : Fin (n+1) → Z) : e (T s)=swapSample i (e s) := by
    rw [hform,hform]
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · by_cases hj : j=i
      · subst j; simp [T,τ,swapSample]
      · have hji : j.castSucc ≠ i.castSucc := Fin.castSucc_injective _ |>.ne hj
        simp [T,τ,swapSample,Function.update_of_ne hj,Equiv.swap_apply_of_ne_of_ne hji (Fin.castSucc_ne_last j)]
    · simp [T,τ,swapSample]
  have hh := he.comp (hT.comp he.symm)
  convert! hh using 1
  exact funext fun q ↦ by simp only [Function.comp_apply,hcomm,MeasurableEquiv.apply_symm_apply]

end
end LastIterate.Exact
