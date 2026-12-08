module
public import LastIterate.Refinement.TailErrors
public import LastIterate.Refinement.TailAbsorption

/-! Integration step of refine:expectation. This theorem is a proved
implication from the actual recursive tail estimate, not a substitute
for proving that estimate on the protocol's stopped experiment. -/
@[expose] public section
namespace LastIterate.Refinement
open Set Real MeasureTheory LastIterate.Localization
noncomputable def tailError (d : ℕ) (A B b U L : ℝ) : ℝ :=
  exp (-L/10^12)+80*d*exp (-((b*L/((20*d+1)*sqrt (U*refineLog d)))^2/10^13))+
    (B*(1+d+log (1+L)+A)/L)^2

theorem integrated_tail {T B b U : ℝ} (hB : 0≤B) (hb : 0<b) (hU : 2≤U) :
    ∃ K : ℝ,0<K ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {X : Ω → ℝ} (_ : Integrable X P) (_ : 0≤ᵐ[P] X) {d : ℕ} (_ : 0<d) {A : ℝ} (_ : 0≤A),
      (∀ L : ℝ,T*(1+A^2+dimPenalty d)≤L →
        P.real {w | 4*L<X w}≤P.real {w | L≤X w}/16+tailError d A B b U L) →
      (∫ w,X w ∂P)≤K*(A^2+dimPenalty d) := by
  let N := 1+100000000*(1+U)/b
  have hN : 1≤N := by dsimp [N]; linarith only [div_nonneg (show 0≤100000000*(1+U) by linarith) hb.le]
  obtain ⟨T',hT',hscale⟩ := level_scale hN
  let F := max (10^12:ℝ) (max T T')
  have hF₀ : (10:ℝ)^12≤F := le_max_left ..
  have hFT : T≤F := (le_max_left ..).trans (le_max_right ..)
  have hFT' : T'≤F := (le_max_right ..).trans (le_max_right ..)
  have hF : 1≤F := by linarith only [hF₀]
  let H := 162+(8*B)^2
  have hH : 0<H := by dsimp [H]; positivity
  refine ⟨16*(1+2*H)*F,by positivity [zero_lt_one.trans_le hF],?_⟩
  intro Ω _ P _ X hi hn d hd A hA ht
  let V := 1+A^2+dimPenalty d
  let S := F*V
  let u := U*refineLog d
  let j := 20*(d:ℝ)+1
  let y := b*S/(j*sqrt u)
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hd₀ : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨hℓ,hℓd,_⟩ := refine_log hd
  have hk : (d:ℝ)≤dimPenalty d := (le_div_iff₀ (zero_lt_one.trans_le hℓ)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hℓd hd₀.le])
  have hV : 1≤V := by dsimp [V];linarith only [hd₁,hk,sq_nonneg A]
  have hS : V≤S := le_mul_of_one_le_left (zero_le_one.trans hV) hF
  have hS₁ := hV.trans hS
  have hSA : A≤S := (show A≤V by dsimp [V];nlinarith only [sq_nonneg (A-1),sq_nonneg A,hk,hd₀.le]).trans hS
  have hSd : (d:ℝ)≤S := (show (d:ℝ)≤V by dsimp [V];linarith only [sq_nonneg A,hk]).trans hS
  have hf : F≤S := le_mul_of_one_le_right (zero_le_one.trans hF) hV
  have hu : 1≤u := one_le_mul_of_one_le_of_one_le (by linarith) hℓ
  have hj : 0<j := by dsimp [j]; positivity
  have hroot : 0<sqrt u := sqrt_pos.mpr (zero_lt_one.trans_le hu)
  have hr : sqrt u≤u := by
    have h := one_le_sqrt.mpr hu
    nlinarith only [sq_sqrt (zero_le_one.trans hu),mul_nonneg hroot.le (sub_nonneg.mpr h)]
  have hwidth : N*(sqrt d*refineLog d)≤S/j :=
    (hscale hd A S (mul_le_mul_of_nonneg_right hFT' (zero_le_one.trans hV))).2.2.1
  have hnB : 100000000*U≤b*N := by
    dsimp [N]; field_simp; nlinarith only [hb.le]
  have hε : 100000000*sqrt d≤y := by
    apply (le_div_iff₀ (mul_pos hj hroot)).mpr
    have h₁ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hj).mp hwidth) hb.le
    have h₂ := mul_le_mul_of_nonneg_right hnB
      (show 0≤sqrt (d:ℝ)*refineLog d*j by positivity [zero_le_one.trans hℓ])
    have h₃ := mul_le_mul_of_nonneg_left hr (show 0≤sqrt (d:ℝ)*j by positivity)
    dsimp only [u] at h₃; nlinarith only [h₁,h₂,h₃]
  have hG : (d:ℝ)+1≤y^2/10^13 := by
    have h := pow_le_pow_left₀ (by positivity : 0≤100000000*sqrt (d:ℝ)) hε 2
    rw [mul_pow,sq_sqrt hd₀.le] at h; nlinarith only [h,hd₁]
  have hmain := absorb_scaled_tail hi hn (S:=S) (B:=H) (zero_lt_one.trans_le hS₁) (fun t h ↦ by
    have hp := (zero_lt_one.trans h)
    have hst : S≤S*t := le_mul_of_one_le_right (zero_le_one.trans hS₁) h.le
    have ha := ht (S*t) ((mul_le_mul_of_nonneg_right hFT (zero_le_one.trans hV)).trans hst)
    apply ha.trans; apply add_le_add_right
    have hex : exp (-(S*t)/10^12)≤exp (-t) := exp_le_exp.mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right (hF₀.trans hf) hp.le])
    have hg := gaussian_union_error hd₀.le h.le hG
    have he : (b*(S*t)/(j*sqrt u))^2/10^13=(y^2/10^13)*t^2 := by dsimp only [y];ring
    change 80*d*exp (-(y^2/10^13*t^2))≤_ at hg
    rw [←he] at hg
    have hk' := logarithmic_cut_error hS₁ hSd hSA hA hd₀.le hB h.le
    change exp (-(S*t)/10^12)+80*(d:ℝ)*exp (-((b*(S*t)/(j*sqrt u))^2/10^13))+_≤H*_
    dsimp only [H];linarith only [hex,decay_neg h.le,hg,hk'])
  apply hmain.trans
  change 8*(1+2*H)*(F*(1+A^2+dimPenalty d))≤_
  have h₁ := mul_le_mul_of_nonneg_left (show 1+A^2+dimPenalty d≤2*(A^2+dimPenalty d) by
    linarith only [hd₁,hk,sq_nonneg A]) (show 0≤(8*(1+2*H))*F by positivity [zero_le_one.trans hF])
  linarith only [h₁]

end LastIterate.Refinement
