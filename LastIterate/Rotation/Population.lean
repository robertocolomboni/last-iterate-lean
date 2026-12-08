module

public import LastIterate.Rotation.Chronology
public import LastIterate.Rotation.FreshCost
public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence. -/
public section
namespace LastIterate.Rotation.SampleLoss
open Set Filter MeasureTheory ProbabilityTheory Scalar.Chain
variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
variable {H : Set ℝ} {μ : Measure Z} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
variable {loss : ℝ → Z → ℝ} {L : Z → ℝ} (l : SampleLoss H μ loss L) {η : ℝ} (hη : 0<η)
include l hη

/-- Expose only the final coordinate of the true finite product.
Fubini on this decomposition integrates the fixed-state copy bound,
without any regular conditional distribution on the observation type. -/
theorem product_population (w u : H) (n : ℕ) :
    (∫ z,populationRisk μ loss (l.path hη w (n+1) z)-populationRisk μ loss u ∂law μ (n+1)) ≤
      |w.val-u.val|^2/(2*((n+1:ℕ):ℝ)*η) + Real.sqrt 2*η*(∫ z,L z^2 ∂μ) := by
  let X := l.path hη w (n+1)
  let A (z : Fin (n+1) → Z) := populationRisk μ loss (X z)-populationRisk μ loss u
  let D (z : Fin (n+1) → Z) := loss (X z) (z (Fin.last n))-loss u (z (Fin.last n))
  let c := Real.sqrt 2*η*(∫ z,L z^2 ∂μ)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Z) (Fin.last n)
  have he : MeasurePreserving e (law μ (n+1)) (μ.prod (law μ n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) (Fin.last n)
  have heq (z : Fin (n+1) → Z) : e z = (z (Fin.last n),fun i : Fin n ↦ z i.castSucc) := by
    ext <;> simp [e,Fin.init]
  let V := l.path hη w n
  let C (q : Z × (Fin n → Z)) :=
    (populationRisk μ loss (l.update η hη (V q.2) q.1)-populationRisk μ loss u) -
      (loss (l.update η hη (V q.2) q.1) q.1-loss u q.1)
  have hs (z : Fin (n+1) → Z) : C (e z)=A z-D z := by rw [heq]; rfl
  have hA : Integrable A (law μ (n+1)) := l.risk_gap_integrable (l.path_meas hη w _) u (l.path_dist_L2 hη w u _)
  have hD : Integrable D (law μ (n+1)) := l.gap_integrable (l.path_meas hη w _) u
    (measurable_pi_apply _) (l.second.comp_measurePreserving (measurePreserving_eval (fun _ : Fin (n+1) ↦ μ) _))
    (l.path_dist_L2 hη w u _)
  have hC : Integrable C (μ.prod (law μ n)) := (he.integrable_comp_emb e.measurableEmbedding).mp
    (by simpa only [Function.comp_def,hs] using (show Integrable (fun z ↦ A z-D z) _ from hA.sub hD))
  have hcost : (∫ z,A z-D z ∂law μ (n+1)) ≤ c := calc
    _ = ∫ q,C q ∂μ.prod (law μ n) := by simpa only [hs] using he.integral_comp' C
    _ = ∫ v,∫ z,C (z,v) ∂μ ∂law μ n := integral_prod_symm _ hC
    _ ≤ ∫ _ : Fin n → Z,c ∂law μ n := integral_mono hC.integral_prod_right (integrable_const _)
      (fun v ↦ l.fixed_replacement hη (V v) u)
    _ = _ := by simp
  rw [integral_sub hA hD] at hcost
  have htrain := l.path_training hη w u n
  change (∫ z,D z ∂law μ (n+1)) ≤ _ at htrain
  change (∫ z,A z ∂law μ (n+1)) ≤ _+c
  linarith

omit [IsProbabilityMeasure μ] in
theorem recorded_path {n : ℕ} (w : H) (z : Fin n → Z) (W : Fin (n+1) → H) (h₀ : W 0=w)
    (hs : ∀ i : Fin n, IsExactProx H (fun x ↦ loss x (z i)) η (W i.castSucc) (W i.succ)) :
    W (Fin.last n) = l.path hη w n z := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have hr := ih (fun i ↦ z i.castSucc) (fun i ↦ W i.castSucc) h₀ (fun i ↦ hs i.castSucc)
    have hu := (hs (Fin.last n)).unique (l.update_exact hη (W (Fin.last n).castSucc) _) hη (l.convex _)
    change W (Fin.last (n+1)) = l.update η hη (l.path hη w n (fun i ↦ z i.castSucc)) (z (Fin.last n))
    rw [← hr]
    exact Subtype.ext hu

omit [IsProbabilityMeasure P] in
/-- The proposition on the original iid experiment and arbitrary
almost-surely exact recorded path. M is used only through its square;
there is no support bound on L(Z) or boundedness assumption on H. -/
theorem scalar_rotation {n : ℕ} (hn : 0<n) {M : ℝ} (hM : (∫ z,L z^2 ∂μ)≤M^2)
    (w u : H) (Y : Fin n → Ω → Z) (hm : ∀ i,Measurable (Y i)) (hi : iIndepFun Y P)
    (hlaw : ∀ i,P.map (Y i)=μ) (W : Fin (n+1) → Ω → H)
    (h₀ : ∀ᵐ ω ∂P,W 0 ω=w)
    (hs : ∀ᵐ ω ∂P,∀ i : Fin n,IsExactProx H (fun x ↦ loss x (Y i ω)) η (W i.castSucc ω) (W i.succ ω)) :
    (∫ ω,populationRisk μ loss (W (Fin.last n) ω)-populationRisk μ loss u ∂P) ≤
      |w.val-u.val|^2/(2*n*η)+Real.sqrt 2*η*M^2 := by
  let Zs (ω : Ω) := fun i ↦ Y i ω
  have hZ : MeasurePreserving Zs P (law μ n) := ⟨Measurable.of_eval hm,by
    simpa only [Zs,law,hlaw] using hi.map_fun_eq_pi_map (fun i ↦ (hm i).aemeasurable)⟩
  let A (z : Fin n → Z) := populationRisk μ loss (l.path hη w n z)-populationRisk μ loss u
  have hA : Measurable A := (l.risk_measurable.comp (l.path_meas hη w n)).sub_const _
  calc
    _ = ∫ ω,A (Zs ω) ∂P := integral_congr_ae (by
      filter_upwards [h₀,hs] with ω hinit hsteps
      rw [l.recorded_path hη w (Zs ω) (fun i ↦ W i ω) hinit hsteps])
    _ = ∫ z,A z ∂law μ n := by
      rw [← hZ.map_eq]
      exact (integral_map hZ.measurable.aemeasurable hA.aestronglyMeasurable).symm
    _ ≤ |w.val-u.val|^2/(2*n*η)+Real.sqrt 2*η*(∫ z,L z^2 ∂μ) := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      exact l.product_population hη w u m
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hM (by positivity)) _

omit [IsProbabilityMeasure P] in
/-- Distance-to-a-minimizer addendum; the excess uses the infimum over
the original feasible set and the same population risk as above. -/
theorem scalar_rotation_excess {n : ℕ} (hn : 0<n) {M D : ℝ} (hM : (∫ z,L z^2 ∂μ)≤M^2)
    (w : H) (hmin : ∃ u : H, IsMinOn (populationRisk μ loss) H u ∧ |w.val-u.val|≤D)
    (Y : Fin n → Ω → Z) (hm : ∀ i,Measurable (Y i)) (hi : iIndepFun Y P) (hlaw : ∀ i,P.map (Y i)=μ)
    (W : Fin (n+1) → Ω → H) (h₀ : ∀ᵐ ω ∂P,W 0 ω=w)
    (hs : ∀ᵐ ω ∂P,∀ i : Fin n,IsExactProx H (fun x ↦ loss x (Y i ω)) η (W i.castSucc ω) (W i.succ ω)) :
    (∫ ω,excessRisk H μ loss (W (Fin.last n) ω) ∂P) ≤ D^2/(2*n*η)+Real.sqrt 2*η*M^2 := by
  obtain ⟨u,hmin,hu⟩ := hmin
  simp_rw [excessRisk,optimalRisk_eq_of_min u.2 hmin]
  exact (l.scalar_rotation hη hn hM w u Y hm hi hlaw W h₀ hs).trans
    (add_le_add_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu 2) (by positivity)) _)

end LastIterate.Rotation.SampleLoss
