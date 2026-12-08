module

public import LastIterate.Panel.LocalScores
public import LastIterate.Trajectory

/-! # The samplewise weighted suffix calculation in `panel:local` -/
public section
namespace LastIterate.Panel

open MeasureTheory ProbabilityTheory Set LastIterate.Signs
open scoped RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k n : ℕ}

/-- Weighted squared distances telescope to the source's oriented chord,
not the absolute value of an inner product. -/
theorem weighted_chord_identity (x a : E) (w : Fin k → E) (β : Fin k → ℝ) (hβ : ∑ i, β i = 1) :
    ∑ i, β i*(‖a-w i‖^2-‖x-w i‖^2) = ‖x-a‖^2 - 2*⟪x - ∑ i, β i • w i,x-a⟫ := by
  have hi (i : Fin k) : ‖a-w i‖^2-‖x-w i‖^2 = ‖x-a‖^2 - 2*⟪x-w i,x-a⟫ := by
    have h := norm_sub_sq_real (x-w i) (x-a)
    rw [show (x-w i)-(x-a) = a-w i by abel] at h
    linarith
  simp_rw [hi,inner_sub_left,sum_inner,real_inner_smul_left,mul_sub]
  simp_rw [Finset.sum_sub_distrib,← Finset.sum_mul,hβ,one_mul]
  rw [Finset.mul_sum]
  ring_nf

/-- Weight and telescope the actual one-step assumption on any contiguous
suffix. The comparator list is arbitrary; it is not required to be
independent of these pathwise inequalities. -/
theorem telescope_weighted_suffix {H : Set E} {W : ℕ → E} {L : ℕ → E → ℝ} {η : ℝ}
    (hs : HasSteps H W L η 1 n) (w : Fin k → H) (β : Fin k → ℝ)
    (hb : ∀ i, 0 ≤ β i) (hβ : ∑ i,β i = 1) {s j : ℕ} (hn : s+j ≤ n) :
    2*η*(∑ l ∈ Finset.range j, (L (s+l) (W (s+l)) - ∑ i, β i*L (s+l) (w i))) ≤
      ‖W (s+j)-W s‖^2 - 2*⟪W (s+j) - ∑ i, β i • (w i:E), W (s+j)-W s⟫ + j*η^2 := by
  let z i l := L (s+l) (W (s+l)) - L (s+l) (w i)
  have ht (i) := mul_le_mul_of_nonneg_left (hs.telescope (w i).property hn) (hb i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ ht i)
  have hu (l) : L (s+l) (W (s+l)) - ∑ i, β i*L (s+l) (w i) = ∑ i, β i * z i l := by
    simp [z,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hβ]
  calc
    _ = ∑ i, β i*(2*η*(∑ l ∈ Finset.range j, z i l)) := by
      simp_rw [hu,Finset.sum_comm (s := Finset.range j) (t := Finset.univ), ← Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _; ring
    _ ≤ _ := h.trans_eq (by
      simp only [one_pow,mul_one,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hβ,one_mul,
        weighted_chord_identity (W (s+j)) (W s) (fun i ↦ (w i:E)) β hβ])

variable {d : ℕ} {Z A : Type*} [MeasurableSpace Z] {μ : Measure Z}
variable {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ}

/-- The samplewise supporting-plane inequality, with the same centered
score from the sign event, and the predictable-slope error paired with
`y-x`. -/
theorem sample_gap_support (v : A → H) (w : Fin k → A → H) (h : A → Z → RowVector d)
    (a : A) (x y : H) (β : Fin k → ℝ) (hβ : ∑ i,β i = 1) (z : Z)
    (hs : RelativeSupport H (fun y ↦ loss y z) (v a) (h a z)) :
    populationRisk μ loss (v a) + ⟪∫ z', h a z' ∂μ,(y:RowVector d)-v a⟫ - ∑ i, β i*populationRisk μ loss (w i a) +
      ⟪panelPack ((x:RowVector d)-(v a:RowVector d)) β,panelScore μ loss v w h a z⟫ + ⟪h a z - ∫ z', h a z' ∂μ,(y:RowVector d)-x⟫ ≤
        loss y z - ∑ i, β i*loss (w i a) z := by
  have hp := hs y y.property
  rw [panelScore_identity _ _ _ _ _ _ hβ,inner_sub_left]
  simp only [inner_sub_right] at hp ⊢
  linarith

/-- At a sign-successful lag, the actual final inner-product inequality
follows by telescoping. `floor` is the affine-plane lower bound; `noise`
is the magnitude allowed in the centered slope sum. Keeping the distance
and unit-step corrections explicit avoids losing the coefficient `η` in
front of the chord norm. -/
theorem successful_lag_chord {W : ℕ → H} (z : ℕ → Z) {η : ℝ} (hη : 0 ≤ η)
    (step : HasSteps H (fun i ↦ (W i:RowVector d)) (fun i y ↦ loss y (z i)) η 1 n)
    (v : A → H) (w : Fin k → A → H) (h : A → Z → RowVector d) (a : A)
    (supp : ∀ z, RelativeSupport H (fun y ↦ loss y z) (v a) (h a z))
    (β : Fin k → ℝ) (hb : ∀ i,0 ≤ β i) (hβ : ∑ i,β i = 1) {s j : ℕ} (hn : s+j ≤ n)
    (floor noise : ℝ)
    (hfloor : ∀ l < j, floor ≤ populationRisk μ loss (v a) + ⟪∫ z', h a z' ∂μ,(W (s+l):RowVector d)-v a⟫)
    (hnoise : -noise ≤ ∑ l ∈ Finset.range j, ⟪h a (z (s+l)) - ∫ z', h a z' ∂μ,(W (s+l):RowVector d)-W (s+j)⟫)
    (hwin : -‖(W (s+j):RowVector d) - ∑ i, β i • (w i a:RowVector d)‖ ≤
      ∑ l ∈ Finset.range j, ⟪panelPack ((W (s+j):RowVector d)-(v a:RowVector d)) β,panelScore μ loss v w h a (z (s+l))⟫) :
    let x := (W (s+j):RowVector d)
    let p := x-∑ i, β i • (w i a:RowVector d)
    ⟪p,x-W s⟫ ≤ η*‖p‖ + η*j*(∑ i, β i*populationRisk μ loss (w i a) - floor) +
      η*noise + (‖x-W s‖^2 + j*η^2)/2 := by
  let Fbar := ∑ i, β i*populationRisk μ loss (w i a)
  let x := (W (s+j):RowVector d)
  let p := x - ∑ i, β i • (w i a:RowVector d)
  let win l := ⟪panelPack (x-(v a:RowVector d)) β,panelScore μ loss v w h a (z (s+l))⟫
  let err l := ⟪h a (z (s+l)) - ∫ z', h a z' ∂μ,(W (s+l):RowVector d)-x⟫
  let gap l := loss (W (s+l)) (z (s+l)) - ∑ i, β i*loss (w i a) (z (s+l))
  have hh (l) (hl : l ∈ Finset.range j) : floor-Fbar+win l+err l ≤ gap l := by
    refine le_trans ?_ (sample_gap_support (μ := μ) v w h a (W (s+j)) (W (s+l)) β hβ (z (s+l)) (supp _))
    change floor-Fbar+win l+err l ≤ (populationRisk μ loss (v a)+_)-Fbar+win l+err l
    linarith only [hfloor l (Finset.mem_range.mp hl)]
  have hsum := Finset.sum_le_sum hh
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  change -‖p‖ ≤ ∑ l ∈ Finset.range j,win l at hwin
  change -noise ≤ ∑ l ∈ Finset.range j,err l at hnoise
  have ht := telescope_weighted_suffix step (fun i ↦ w i a) β hb hβ hn
  change 2*η*(∑ l ∈ Finset.range j,gap l) ≤ ‖x-(W s:RowVector d)‖^2 - 2*⟪p,x-(W s:RowVector d)⟫ + j*η^2 at ht
  have hl : (j:ℝ)*(floor-Fbar) - ‖p‖ - noise ≤ ∑ l ∈ Finset.range j, gap l := by linarith only [hsum,hwin,hnoise]
  change ⟪p,x-(W s:RowVector d)⟫ ≤ η*‖p‖ + η*j*(Fbar-floor) + η*noise + (‖x-(W s:RowVector d)‖^2+j*η^2)/2
  nlinarith only [ht,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*η)]

end LastIterate.Panel
