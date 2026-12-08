module
public import LastIterate.Spectral.ShrunkMoments
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement Refined
open scoped BigOperators
variable {Ω Z : Type*} {d n : ℕ} {H : Set (Euc d)} {f : Euc d → ℝ}

theorem double_residual (o : ProxObjective H f) {a b : ℝ} (ha : 0<a) (hb : 0<b) (hba : b≤2*a) (x : Euc d) :
    o.proxDisplacement b x≤3*o.proxDisplacement a x := by
  let q := o.prox a ha x
  have hspec := (o.prox_spec ha x).1
  have hp := o.proxDisplacement_le_of_support hb hspec (o.prox_support ha x)
  have hl := o.proxDisplacement_le_add_dist hb x q
  have he : ‖x-q‖=o.proxDisplacement a x := (o.proxDisplacement_eq ha x).symm
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),he] at hp
  rw [he] at hl
  have hh : b*a⁻¹≤2 := by rw [←div_eq_mul_inv];exact (div_le_iff₀ ha).mpr hba
  have hnon := (norm_nonneg (x-q)).trans_eq he
  nlinarith only [hp,hl,mul_le_mul_of_nonneg_right hh hnon]

theorem center_bridge (o : ProxObjective H f) (X : ℕ → Ω → Euc d) (w : Ω) {m l : ℕ}
    (hm : 0<m) (hlm : l≤m) (hmn : m≤n) :
    envelopeAt o (X n w) m-envelopeAt o (X (n-m) w) (l+m:ℕ) ≤ (5/(m:ℝ))*(rowRadius o X n m w)^2 := by
  let a := X (n-m) w
  let b := X n w
  let t := (l:ℝ)+m
  have hM : 0<(m:ℝ) := Nat.cast_pos.mpr hm
  have ht : 0<t := by dsimp [t]; positivity
  let p := o.prox t ht a
  have his : p∈H := (o.prox_spec ht a).1
  have hd := lagDiameter_spec X n m w (le_refl m)
  rw [Nat.sub_add_cancel hmn] at hd
  have he := o.proxDisplacement_eq ht a
  have hr := double_residual o hM ht (by dsimp [t];linarith only [(Nat.cast_le.mpr hlm : (l:ℝ)≤m)]) a
  let r := o.proxDisplacement m a
  let D := lagDiameter X n m w
  have hR : 0≤r := by dsimp [r];rw [o.proxDisplacement_eq hM]; positivity
  have hD := (norm_nonneg _).trans hd
  have hdist : ‖b-p‖≤3*(D+r) := by
    have h := norm_sub_le_norm_sub_add_norm_sub b a p
    change o.proxDisplacement t a=‖a-p‖ at he
    change ‖b-a‖≤D at hd
    change 0≤D at hD
    change o.proxDisplacement t a≤3*r at hr
    linarith only [h,he,hd,hD,hr]
  have test := moreau_test o hM b his
  have hnon : 0≤(o.proxDisplacement t a)^2/(2*t) := by positivity
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
  change envelopeAt o b m-envelopeAt o a (l+m:ℕ)≤(5/(m:ℝ))*(D+r)^2
  simp only [Nat.cast_add,envelopeAt,dite_eq_left hM,show (l:ℝ)+m=t by rfl,dite_eq_left ht]
  change moreau o m hM b-(f p+(o.proxDisplacement t a)^2/(2*t))≤_
  have hpen : ‖b-p‖^2/(2*m)≤(5/(m:ℝ))*(D+r)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have eq : (5/(m:ℝ))*(D+r)^2*(2*m)=10*(D+r)^2 := by field_simp;ring
    rw [eq]; nlinarith only [hsq,sq_nonneg (D+r)]
  linarith only [test,hnon,hpen]
end LastIterate.Spectral
