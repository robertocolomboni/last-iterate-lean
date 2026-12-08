module
public import LastIterate.Manuscript.ConstantRates
import all LastIterate.Manuscript.ConstantRates
import all LastIterate.Manuscript.ConstantPolicy
import all LastIterate.Manuscript.AverageConfidence

/-! Both two-sided comparisons in Proposition prop:constant-confidence,
uniform in the positive scales, the actual problem-dependent step policies,
and both algorithms. -/
public section
namespace LastIterate.ConstantConfidence
open Set MeasureTheory Real Filter ConfidenceScalar WorstCase
open scoped Topology

theorem constant_confidence_cost {d : ℕ} (hd : 0<d) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (hn : 0<n) {D G : ℝ},0<D → 0<G → ∀ b : Bool,
        ((1/128:ℝ)*(log (n:ℝ))^(1/4:ℝ)≤cost d n D G b hn (polynomialRange n) ∧
          cost d n D G b hn (polynomialRange n)≤C*(log (n:ℝ))^(1/4:ℝ)) ∧
        ((1/128:ℝ)*(n:ℝ)^(1/6:ℝ)≤cost d n D G b hn fullRange ∧
          cost d n D G b hn fullRange≤C*(n:ℝ)^(1/6:ℝ)) := by
  obtain ⟨C₀,hC₀,hP⟩ := fixed_bounded_probability hd
  have hN : Tendsto (fun n : ℕ ↦ log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨3*C₀,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℕ),hN.eventually_ge_atTop 24,log_rpow_eventually]
    with n hn16 hlog hnlog
  intro hn D G hD hG b
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  let q := (log (n:ℝ))^(1/4:ℝ)
  let r := root6 (n:ℝ)
  have hq : 0<q := rpow_pos_of_pos (by linarith) _
  have hr : 0<r := rpow_pos_of_pos hn' _
  have hbnd (J : Set ℝ) : BddBelow {K : ℝ | 0≤K ∧ ∃ policy : Policy d,
      Uniform d n D G b hn J policy K} := ⟨0,fun _ h ↦ h.1⟩
  have upper (J : Set ℝ) (α f : ℝ) (hα : 0<α) (hf : 0≤f)
      (hJ : ∀ δ∈J,0<δ ∧ δ<1)
      (hcal : ∀ δ∈J,min 1 (1/((n:ℝ)*α)+α*log (exp 1/δ))≤
        f*min 1 (sqrt (log (exp 1/δ)/n))) :
      ∃ p : Policy d,Uniform d n D G b hn J p (C₀*f) := by
    let η := D*α/G
    have hη : 0<η := by dsimp [η];positivity
    let p : Policy d := fun _ ↦ StepLaw.fixed η hη
    refine ⟨p,?_⟩
    intro I hdia R hR ht δ hδ
    obtain ⟨hδ0,hδ1⟩ := hJ δ hδ
    have hp := hP hn hD hG hη hδ0 hδ1 I hdia R hR ht
    have ha : η*G/D=α := by dsimp [η];field_simp
    dsimp only at hp
    rw [ha] at hp
    apply hp.trans (measureReal_mono ?_)
    intro ω hω
    have hh := hcal δ hδ
    have hs := mul_le_mul_of_nonneg_left hh (show 0≤C₀*(D*G) by positivity)
    change _≤C₀*f*(D*G*min 1 (sqrt (log (exp 1/δ)/n)))
    exact hω.trans (by nlinarith only [hs])
  have hpoly : ∃ p : Policy d,Uniform d n D G b hn (polynomialRange n) p (C₀*(3*q)) :=
    upper (polynomialRange n) (1/(sqrt (n:ℝ)*q)) (3*q) (by positivity) (by positivity)
      (fun δ hδ ↦ ⟨(show 0<1/(n:ℝ) by positivity).trans_le hδ.1,hδ.2.trans_lt (by norm_num)⟩)
      (fun _ hδ ↦ polynomial_calibration hn (by linarith) hδ)
  have hfull : ∃ p : Policy d,Uniform d n D G b hn fullRange p (C₀*(2*r)) :=
    upper fullRange (1/r^4) (2*r) (by positivity) (by positivity)
      (fun δ hδ ↦ ⟨hδ.1,hδ.2.trans_lt (by norm_num)⟩) (fun _ hδ ↦ full_calibration hn hδ)
  have hpolyMem : C₀*(3*q) ∈ {K : ℝ | 0≤K ∧ ∃ p : Policy d,
      Uniform d n D G b hn (polynomialRange n) p K} := ⟨by positivity,hpoly⟩
  have hfullMem : C₀*(2*r) ∈ {K : ℝ | 0≤K ∧ ∃ p : Policy d,
      Uniform d n D G b hn fullRange p K} := ⟨by positivity,hfull⟩
  obtain ⟨k,_,hk,hkn,hkroot,hkδ₀,hkδ₁,hkcompare⟩ := polynomial_grid hn16 hlog hnlog
  obtain ⟨m,_,hm,hmn,hmroot,hmδ₀,hmδ₁,hmcompare⟩ := full_grid hn16
  have lower (J : Set ℝ) (k : ℕ) (hk : 1≤k) (hkn : k≤n)
      (hkr : ((k:ℝ)^(1/4:ℝ))^3≤sqrt n) (hδ₀ : (1/16:ℝ)∈J) (hδ₁ : (1/4:ℝ)^k/4∈J)
      (hne : {K : ℝ | 0≤K ∧ ∃ p : Policy d,Uniform d n D G b hn J p K}.Nonempty) :
      (1/64:ℝ)*(k:ℝ)^(1/4:ℝ)≤cost d n D G b hn J := by
    apply le_csInf hne
    rintro K ⟨_,p,hp⟩
    exact policy_lower_at_k hd hD hG hn hk hkn hkr hδ₀ hδ₁ b p hp
  have hpolyL := lower (polynomialRange n) k hk hkn hkroot hkδ₀ hkδ₁ ⟨_,hpolyMem⟩
  have hfullL := lower fullRange m hm hmn hmroot hmδ₀ hmδ₁ ⟨_,hfullMem⟩
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (show (1/128:ℝ)*q≤(1/64:ℝ)*(k:ℝ)^(1/4:ℝ) by linarith only [hkcompare]).trans hpolyL
  · exact (csInf_le (hbnd (polynomialRange n)) hpolyMem).trans_eq (by ring)
  · exact (show (1/128:ℝ)*r≤(1/64:ℝ)*(m:ℝ)^(1/4:ℝ) by linarith only [hmcompare]).trans hfullL
  · apply (csInf_le (hbnd fullRange) hfullMem).trans
    change C₀*(2*r)≤3*C₀*r
    nlinarith only [mul_nonneg hC₀.le hr.le]

end LastIterate.ConstantConfidence
