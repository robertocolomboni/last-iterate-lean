module
public import LastIterate.Refined.SelectedRows
public import LastIterate.Refined.SelectedGeometry
public import LastIterate.Cross.AnchorPath

/-! Count only the levels actually retained, using their measurable lists
at the true forecast anchors and the certificates at the next retained level. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory Real Panel Signs Panel.Commit Cross
variable {Ω Z : Type*} [MeasurableSpace Z] {d n m r Q : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {η : ℝ} {W : ℕ → Ω → H} {x₀ : H}

noncomputable def retained (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n m Q r c : ℕ) (L h z v : ℝ) (w : Ω × Bank m n r) : Finset (Fin m) :=
  let W' := fun a ↦ W a ∘ (Prod.fst : Ω × Bank m n r → Ω)
  accepted (ordinaryTimes o hη W' n m c L h) c
    (acceptCell o hη W' n Q r c L h z v (fun i ↦ stageK m n r i.val)) w

theorem retained_count (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (hH : Convex ℝ H) (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d)
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    {L h z v C γ u : ℝ} (hQ : 0<Q) (hL : 1≤L) (hh : 0<h) (hk : cutoff n Q (r+1) L<n)
    (w : Ω × Bank m n (r+1)) (level : Fin m → ℝ) :
    let c := n-cutoff n Q (r+1) L
    let W' := fun a ↦ W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let τ := ordinaryTimes o hη W' n m c L h
    let V a := forecastValue o hη W n a w.1
    let B := 4*(exp 1*4380000)*sqrt u
    (∀ i,level i≤3*L) → (∀ i j,i<j → level i+h≤level j) →
    (∀ i,V (τ i w)∈Icc (level i) (level i+2)) → StrictMono (fun i ↦ τ i w) →
    (∀ i s, s≤c → w∈levelOpen o hη W' n Q (r+1) c L h z i s →
      cellGood g o hη x₀ W hH hg n Q c L h z v u C γ i s w) →
    (∀ (i : Fin m) s, s≤c → ∀ b,stopT n Q (r+1) L s≤stageK m n (r+1) i.val (stopT n Q (r+1) L s) w b) →
    1≤B → 8*B^2≤h → 2/L+16*B^2/h≤1/(4*sqrt d) → 2+h/8≤L/2 → 2+v+h/8≤h/2 →
    C*(v+u)/γ≤h/8 → γ≤1 → 2+h/8+v+C*u≤h →
    optimalRisk H μ loss+η*(4*L)<populationRisk μ loss (W n w.1) →
    (retained o hη W n m Q (r+1) c L h z v w).card≤4*d := by
  classical
  intro c W' τ V B hlvl hgap hV hstrict hgood hvalid hB hsiz hroom hsep hvar hcap hγ hprior hx
  let acc := acceptCell o hη W' n Q (r+1) c L h z v (fun i : Fin m ↦ stageK m n (r+1) i.val)
  let A := accepted τ c acc w
  change A.card≤4*d
  by_contra! hm
  let e := A.orderEmbOfFin rfl
  let s (k : Fin A.card) := τ (e k) w
  let cen := protoCenter o hη W m n (r+1) L
  let row := protoRow o hη x₀ W m n Q (r+1) L h
  let J (k : Fin A.card) := stopJ n L (s k)
  let t (k : Fin A.card) := stopT n Q (r+1) L (s k)
  let K (k : Fin A.card) := stageK m n (r+1) (e k).val (t k) w
  let pts (k : Fin A.card) := protoPoints g o hη x₀ W hH hg n Q c L h z v (e k) (s k) w
  let terminal (ω : Ω × Bank m n (r+1)) : RowVector d := W n ω.1
  let rep := finalRep g τ A cen row x₀ terminal w
  have has {i} (hi : i∈A) : τ i w≤c ∧ w∈acc i (τ i w) := (Finset.mem_filter.mp hi).2
  have ha (k : Fin A.card) := has (A.orderEmbOfFin_mem rfl k)
  have hop (k : Fin A.card) : w∈levelOpen o hη W' n Q (r+1) c L h z (e k) (s k) := (ha k).2.1.1
  have hsmall (k : Fin A.card) : forecastVariation o hη W n (s k) (n-s k-t k) w.1≤v := (ha k).2.1.2
  have hdata (k : Fin A.card) := hgood (e k) (s k) (ha k).1 (hop k)
  have hwin (k : Fin A.card) := stop_room hQ hL hk (ha k).1
  have hkm (k : Fin A.card) : k.val≤m := k.2.le.trans (by simpa using Finset.card_le_univ A)
  have hq (k : Fin A.card) : cen (e k) (s k) w∈H ∧ 0<J k ∧
      level (e k)-v≤(populationRisk μ loss (cen (e k) (s k) w)-optimalRisk H μ loss)/η ∧
      supportSlope H (populationRisk μ loss) (cen (e k) (s k) w)≤B/sqrt (J k) ∧
      ‖(W n w.1:RowVector d)-cen (e k) (s k) w‖≤B*η*sqrt (J k) := by
    obtain ⟨ht,htJ,hJ,hs,_,_⟩ := hwin k
    refine ⟨(o.feasibleOrbit hη (J k) (W (n-J k) w.1)).2,ht.trans_le htJ,?_,(hdata k).2.1,(hdata k).2.2.1⟩
    have haJ : J k≤n := by change 2*J k≤n-s k at hJ;omega
    have hlow := (abs_le.mp ((within_variation o hη W n (s k) (t k) hs
      (Nat.sub_le_sub_left htJ n) w.1).trans (hsmall k))).1
    have heq : V (n-J k)=(populationRisk μ loss (cen (e k) (s k) w)-optimalRisk H μ loss)/η := by
      simp only [V,forecastValue,show n-(n-J k)=J k by omega]
      rfl
    change -v≤V (n-J k)-V (s k) at hlow
    rw [← heq]
    linarith only [hlow,(hV (e k)).1]
  have hrep k := finalRep_cert g hg τ A cen row x₀ terminal w k
  apply impossible_many_local_panels hm (p.convexOn hH) (by simpa using p.lipschitzOnWith zero_le_one)
    hη (by linarith) hh hB hsiz hroom hsep hvar hcap hγ hprior (W n w.1) hx
    (fun k ↦ level (e k)) (fun k ↦ V (s k)) (fun k ↦ hlvl _) (fun i j hij ↦ hgap _ _ (e.strictMono hij))
    (fun k ↦ hV _) (fun k ↦ row (e k) (s k) w) rep (fun k ↦ cen (e k) (s k) w) J hq
    (fun k ↦ (hrep k).1) (fun k h ↦ (hrep k).2 h) K (fun k b ↦ W (n-K k b) w.1)
    (fun k j ↦ pts k (j.castLE (hkm k)))
  · intro k j
    apply actual_rep_agreement g τ c (fun a ↦ n-stopT n Q (r+1) L a) acc cen row x₀ terminal
      (n-J k) w (e k) (s k) rfl _ k rfl j
    intro i hi hlt
    exact (opening_separated (has hi).2.1.1.2 (hop k).2 (hstrict hlt)).le.trans (hwin k).2.2.2.1
  · intro k
    exact local_prefix (hkm k) ((hdata k).2.2.2 (hsmall k))
  · intro k
    exact selected_row_range o hη x₀ W n Q (r+1) (s k) L h (e k) w (hvalid _ _ (ha k).1)

end LastIterate.Refined

