module
public import LastIterate.Refinement.NoiseMoment
public import LastIterate.Refinement.RunRows
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Finset MeasureTheory Filter Real
open scoped BigOperators
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Filtration ℕ mΩ} {s a : ℕ}

theorem past_scalar_cross_zero {t : ℕ} (hst : s≤t) {A Z : Ω → ℝ}
    (hm : Measurable[G t] A) (hA : MemLp A 2 P) (hZ : MemLp Z 2 P) (hz : P[Z | G t]=ᵐ[P] 0) :
    P[A*Z | G s]=ᵐ[P] 0 := by
  have e := condExp_mul_of_stronglyMeasurable_left (μ:=P) hm.stronglyMeasurable (hA.integrable_mul hZ) (hZ.integrable (by norm_num))
  have hh : P[A*Z | G t]=ᵐ[P] 0 := by
    filter_upwards [e,hz] with w h1 h2; simpa [Pi.mul_apply,h2] using h1
  have ht := (condExp_condExp_of_le (μ:=P) (f:=A*Z) (G.mono hst) (G.le t)).symm.trans (condExp_congr_ae (m:=G s) hh)
  rwa [condExp_zero] at ht

theorem conditional_scalar_isometry (g : ℕ → Ω → ℝ) (k : ℕ) (hs : s≤a)
    (hm : ∀ j<k,Measurable[G (a+j+1)] (g j))
    (hi : ∀ j<k,MemLp (g j) 2 P) (hz : ∀ j<k,P[g j | G (a+j)]=ᵐ[P] 0) :
    P[fun w ↦ (∑ j∈range k,g j w)^2 | G s] =ᵐ[P] P[fun w ↦ ∑ j∈range k,(g j w)^2 | G s] := by
  induction k with
  | zero => simp
  | succ k ih =>
    let A w := ∑ j∈range k,g j w
    let B w := ∑ j∈range k,(g j w)^2
    let Z := g k
    let sq (f : Ω → ℝ) w := f w^2
    have hAm : Measurable[G (a+k)] A := Finset.measurable_sum _ (fun j hj ↦
      (hm j (by have := mem_range.mp hj; omega)).mono (G.mono (by have := mem_range.mp hj; omega)) le_rfl)
    have hA : MemLp A 2 P := memLp_finsetSum _ (fun j hj ↦ hi j (by have := mem_range.mp hj; omega))
    have hZ : MemLp Z 2 P := hi k (by omega)
    have hsqi (f : Ω → ℝ) (h : MemLp f 2 P) : Integrable (sq f) P :=
      (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
    have hBi : Integrable B P := integrable_finsetSum _ (fun j hj ↦ hsqi _ (hi j (by have := mem_range.mp hj; omega)))
    have hcross := past_scalar_cross_zero (G:=G) (s:=s) (t:=a+k) (by omega) hAm hA hZ (hz k (by omega))
    have he₁ : (fun w ↦ (∑ j∈range (k+1),g j w)^2)=sq A+sq Z+(2:ℝ) • (A*Z) := by
      ext w; simp only [sum_range_succ,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,sq,A,Z]; ring
    have he₂ : (fun w ↦ ∑ j∈range (k+1),(g j w)^2)=B+sq Z := by ext w; simp [B,sq,Z,sum_range_succ]
    rw [he₁,he₂]
    have hrec := ih (fun j hj ↦ hm j (by omega)) (fun j hj ↦ hi j (by omega)) (fun j hj ↦ hz j (by omega))
    filter_upwards [condExp_add ((hsqi A hA).add (hsqi Z hZ)) ((hA.integrable_mul hZ).smul (2:ℝ)) (G s),
      condExp_add (hsqi A hA) (hsqi Z hZ) (G s),condExp_add hBi (hsqi Z hZ) (G s),
      condExp_smul (μ:=P) (2:ℝ) (A*Z) (G s),hcross,hrec] with w h1 h2 h3 h4 h5 h6
    change P[sq A | G s] w=P[B | G s] w at h6
    rw [h1,Pi.add_apply,h2,Pi.add_apply,h4,Pi.smul_apply,h5,Pi.zero_apply,smul_zero,add_zero,h6,h3,Pi.add_apply]

/-- The conditional square of the whole sum costs only k copies of the
common envelope, not k². This applies on any event where the conditional
second moment of that envelope is controlled. -/
theorem conditional_scalar_variance (g : ℕ → Ω → ℝ) (k : ℕ) (hs : s≤a)
    (hm : ∀ j<k,Measurable[G (a+j+1)] (g j)) (hi : ∀ j<k,MemLp (g j) 2 P)
    (hz : ∀ j<k,P[g j | G (a+j)]=ᵐ[P] 0) (R : Ω → ℝ) (hR : Integrable R P)
    (hbound : ∀ j<k,∀ᵐ w ∂P,(g j w)^2≤R w) :
    P[fun w ↦ (∑ j∈range k,g j w)^2 | G s] ≤ᵐ[P] fun w ↦ (k:ℝ)*P[R | G s] w := by
  have hsum := conditional_scalar_isometry g k hs hm hi hz
  have hsi := integrable_finsetSum (range k) (fun j hj ↦
    (memLp_two_iff_integrable_sq (hi j (mem_range.mp hj)).aestronglyMeasurable).mp (hi j (mem_range.mp hj)))
  have hle : (fun w ↦ ∑ j∈range k,(g j w)^2)≤ᵐ[P] (k:ℝ) • R := by
    filter_upwards [(Finset.eventually_all (range k)).mpr (fun j hj ↦ hbound j (mem_range.mp hj))] with w hw
    simpa using sum_le_sum hw
  refine hsum.le.trans ((condExp_mono hsi (hR.smul (k:ℝ)) hle).trans ?_)
  exact (condExp_smul (μ:=P) (k:ℝ) R (G s)).le
end LastIterate.Refinement
