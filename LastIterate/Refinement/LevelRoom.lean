module
public import LastIterate.Refinement.LevelScale

/-! With the small variation fraction and slope fraction already fixed,
one level multiplier pays every comparison and energy cost, for all
levels in the tail integral, without weakening K_d. -/
@[expose] public section
namespace LastIterate.Refinement
open Real LastIterate.Localization

theorem quantitative_level_room {U C γ α b M : ℝ} (hU : 2≤U) (hγ : 0<γ)
    (hα : 0<α) (hα' : α≤1/8) (hαC : C*α≤γ/32)
    (hb : 0<b) (hb' : b≤1/16) (hbE : (exp 1*10^12)*b≤α/1000) (hM : 1≤M) :
    ∃ T : ℝ,1≤T ∧ ∀ {d : ℕ},0<d → ∀ A L : ℝ, T*(1+A^2+dimPenalty d)≤L →
      LevelRoom d C γ M A L U α b := by
  classical
  let E := exp 1*10^12
  have hE : 0<E := by dsimp [E];positivity
  let caps : Finset ℝ := {10^15,100*M,32*C/γ,16*C,16*M/α,32*M,1000*E/α,2000000000000/b}
  obtain ⟨K,hK⟩ := caps.finite_toSet.bddAbove
  have hbig : (10:ℝ)^15≤K := hK (by simp [caps] : (10:ℝ)^15∈caps)
  have hcM : 100*M≤K := hK (show _∈caps by simp [caps])
  have hPanel : 32*C≤K*γ := (div_le_iff₀ hγ).mp (hK (show 32*C/γ∈caps by simp [caps]))
  have hCu : 16*C≤K := hK (show _∈caps by simp [caps])
  have hMu : 16*M≤K*α := (div_le_iff₀ hα).mp (hK (show 16*M/α∈caps by simp [caps]))
  have hAng : 32*M≤K := hK (show _∈caps by simp [caps])
  have hVar : 1000*E≤K*α := (div_le_iff₀ hα).mp (hK (show 1000*E/α∈caps by simp [caps]))
  have hZ : 2000000000000≤K*b := (div_le_iff₀ hb).mp (hK (show 2000000000000/b∈caps by simp [caps]))
  let S := 4*K*(1+U)
  have hK₁ : 1≤K := by linarith only [hbig]
  have hS : 4*K≤S := le_mul_of_one_le_right (by linarith) (by linarith)
  obtain ⟨T,hT,hcal⟩ := level_scale (show 1≤S by linarith)
  refine ⟨T,hT,?_⟩;intro d hd A L hLL
  obtain ⟨hA,hL₁,hwidth,hlog⟩ := hcal hd A L hLL
  let u := U*refineLog d
  let h := refineSpacing L d
  let z := b*h/sqrt u
  let v := α*h
  let W := 1+u*sqrt d+log (1+L)
  have hd₁ : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hrt : 1≤sqrt (d:ℝ) := one_le_sqrt.mpr hd₁
  have hℓ := (refine_log hd).1
  have hu : 2≤u := by dsimp only [u];linarith only [le_mul_of_one_le_right (by linarith : 0≤U) hℓ,hU]
  have hu' : 1≤sqrt u := one_le_sqrt.mpr (by linarith)
  have hur : sqrt u≤u := by nlinarith only [sq_sqrt (by linarith : 0≤u),mul_nonneg (sqrt_nonneg u) (sub_nonneg.mpr hu')]
  have hl : 0≤log (1+L) := log_nonneg (by linarith)
  have hfl : 0≤sqrt (d:ℝ)*refineLog d := mul_nonneg (sqrt_nonneg _) (zero_le_one.trans hℓ)
  have hW₁ : 1≤W := by dsimp [W];linarith only [mul_nonneg (by linarith : 0≤u) (sqrt_nonneg (d:ℝ)),hl]
  have hWu : u≤W := by dsimp [W]; linarith only [le_mul_of_one_le_right (by linarith : 0≤u) hrt,hl]
  have hWr : u*sqrt d≤W := by dsimp [W]; linarith
  have hWl : log (1+L)≤W := by dsimp [W]; linarith only [mul_nonneg (by linarith : 0≤u) (sqrt_nonneg (d:ℝ))]
  change S*(sqrt d*refineLog d)≤h at hwidth
  change S*(1+log (1+L))≤h at hlog
  have hscale : K*W≤h := by
    have h₁ := mul_le_mul_of_nonneg_right hS (show 0≤1+log (1+L) by linarith)
    dsimp only [S] at hwidth
    have h₂ := mul_nonneg (show 0≤4*K by linarith) hfl
    dsimp only [W,u]
    linarith only [h₁,hlog,hwidth,h₂,(show 0≤h from div_nonneg (zero_le_one.trans hL₁) (by positivity))]
  have pay {x : ℝ} (hx : x≤W) : K*x≤h := (mul_le_mul_of_nonneg_left hx (zero_le_one.trans hK₁)).trans hscale
  have hKlo : K≤h := by simpa using pay hW₁
  have hh : 0<h := by linarith
  have hhL : h≤L := div_le_self (zero_le_one.trans hL₁) (by linarith : 1≤20*(d:ℝ)+1)
  have hk : 0≤dimPenalty d := div_nonneg (sq_nonneg _) (zero_le_one.trans hℓ)
  have hS₀ : K≤S := by linarith
  have habs : K*(1+A^2+dimPenalty d)≤L :=
    (mul_le_mul_of_nonneg_right hS₀ (by linarith only [hk,sq_nonneg A])).trans hA
  have hfrac := mul_le_mul_of_nonneg_right hα' hh.le
  have hup : 0≤u := by linarith
  have hz_eq : z*sqrt u=b*h := div_mul_cancel₀ _ (by linarith : sqrt u≠0)
  have hUbudget := pay hWu
  have hCbudget : 16*C*u≤h := (mul_le_mul_of_nonneg_right hCu hup).trans hUbudget
  constructor
  change _ ∧ _≤z ∧ 16*z≤L ∧ 2+h/8≤L/2 ∧ 2+v+h/8≤h/2 ∧ C*(v+u)/γ≤h/8 ∧
    2+v+h/8+C*u≤h ∧ M*u≤v/12 ∧ E*(1+log 4+6*log (1+L)+u+sqrt u*z)≤v/12 ∧
    2/L+M*u/h≤1/(4*sqrt d) ∧ M*dimPenalty d/L≤1/100 ∧ 2≤u
  refine ⟨?_,?_,?_,by linarith only [hbig,hKlo,hhL],?_,?_,?_,?_,?_,?_,?_,hu⟩
  · nlinarith only [habs,mul_nonneg (zero_le_one.trans hK₁) hk,
      mul_le_mul_of_nonneg_right hbig (show 0≤1+A^2 by positivity)]
  · apply (le_div_iff₀ (show 0<sqrt u by linarith)).mpr
    have h₁ := mul_le_mul_of_nonneg_right hZ (mul_nonneg hup (sqrt_nonneg (d:ℝ)))
    have h₂ := mul_le_mul_of_nonneg_left (pay hWr) hb.le
    have h₃ := mul_le_mul_of_nonneg_left hur (show 0≤1+sqrt (d:ℝ) by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hrt hup
    nlinarith only [h₁,h₂,h₃,h₄]
  · have hh₁ : z≤b*h := div_le_self (mul_nonneg hb.le hh.le) hu'
    nlinarith only [hh₁,mul_le_mul_of_nonneg_right hb' hh.le,hhL]
  · dsimp [v];linarith only [hfrac,hbig,hKlo]
  · apply (div_le_iff₀ hγ).mpr
    have h₁ := mul_le_mul_of_nonneg_right hPanel hup
    have h₂ := mul_le_mul_of_nonneg_right hUbudget hγ.le
    dsimp [v]; nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hαC hh.le,mul_nonneg hh.le hγ.le]
  · dsimp [v]; linarith only [hfrac,hCbudget,hbig,hKlo]
  · dsimp [v]; nlinarith only [mul_le_mul_of_nonneg_right hMu hup,mul_le_mul_of_nonneg_right hUbudget hα.le,
        mul_nonneg (zero_le_one.trans hM) hup]
  · have hsum : 1+log 4+6*log (1+L)+u≤11*W := by
      linarith only [hW₁,hWl,hWu,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
    have h₁ := mul_le_mul_of_nonneg_left hsum hE.le
    have h₂ := mul_le_mul_of_nonneg_right hVar (zero_le_one.trans hW₁)
    have h₃ := mul_le_mul_of_nonneg_right hscale hα.le
    have h₄ := mul_le_mul_of_nonneg_right (show E*b≤α/1000 from hbE) hh.le
    dsimp only [v]; nlinarith only [h₁,h₂,h₃,h₄,congrArg (E*·) hz_eq,mul_nonneg hα.le hh.le]
  · have h₁ : 16*sqrt d≤L := by
      have hx : sqrt (d:ℝ)≤W := (le_mul_of_one_le_left (sqrt_nonneg _) (show 1≤u by linarith)).trans hWr
      nlinarith only [pay hx,hhL,mul_le_mul_of_nonneg_right (show 16≤K by linarith) (sqrt_nonneg (d:ℝ))]
    have h₂ : 8*M*u*sqrt d≤h := by
      nlinarith only [pay hWr,mul_le_mul_of_nonneg_right hAng (mul_nonneg hup (sqrt_nonneg (d:ℝ))),
        mul_nonneg (mul_nonneg (zero_le_one.trans hM) hup) (sqrt_nonneg (d:ℝ))]
    have h₃ : 2/L≤1/(8*sqrt d) := (div_le_div_iff₀ (by linarith : 0<L) (by positivity : 0<8*sqrt (d:ℝ))).mpr (by linarith)
    have h₄ : M*u/h≤1/(8*sqrt d) := (div_le_div_iff₀ hh (by positivity : 0<8*sqrt (d:ℝ))).mpr (by linarith)
    refine (add_le_add h₃ h₄).trans_eq ?_; ring
  · apply (div_le_div_iff₀ (by linarith : 0<L) (by norm_num : (0:ℝ)<100)).mpr
    nlinarith only [habs,mul_le_mul_of_nonneg_right hcM hk,mul_nonneg (zero_le_one.trans hK₁) (sq_nonneg A),hK₁]

theorem refined_calibration {Q : ℕ} (hQ : 0<Q) {c C γ : ℝ} (hc : 0<c) (hC : 1≤C) (hγ : 0<γ) :
    ∃ U R B α b : ℝ, SamplingRoom Q c C U R B ∧ 0<α ∧ α≤1/8 ∧ 0<b ∧ b≤1/16 ∧
      ∀ M : ℝ,1≤M → ∃ T : ℝ,1≤T ∧ ∀ {d : ℕ},0<d → ∀ A L : ℝ, T*(1+A^2+dimPenalty d)≤L →
      LevelRoom d C γ M A L U α b := by
  obtain ⟨U,R,B,hr⟩ := sampling_room hQ hc hC
  let α := min (1/8:ℝ) (γ/(32*C))
  let b := min (1/16:ℝ) (α/(1000*(exp 1*10^12)))
  have hC₀ := zero_lt_one.trans_le hC
  have hα : 0<α := lt_min (by norm_num) (by positivity)
  have hb : 0<b := lt_min (by norm_num) (by positivity)
  refine ⟨U,R,B,α,b,hr,hα,min_le_left ..,hb,min_le_left ..,?_⟩; intro M hM
  apply quantitative_level_room hr.moment hγ hα (min_le_left ..) _ hb (min_le_left ..) _ hM
  · have hv := (le_div_iff₀ (show 0<32*C by positivity)).mp (show α≤γ/(32*C) from min_le_right ..)
    linarith
  · have hv := (le_div_iff₀ (show 0<1000*(exp 1*10^12) by positivity)).mp (show b≤α/(1000*(exp 1*10^12)) from min_le_right ..)
    linarith

end LastIterate.Refinement
