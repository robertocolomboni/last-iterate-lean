module
public import LastIterate.Schedules.Transfer
public import LastIterate.Schedules.SmallTotal
/-! Horizon-independent arithmetic bridge from block packing and KL to the
two normalized statements. Every scale constraint is subsequently discharged
for the two explicit geometric families; no probabilistic oracle is assumed. -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory AffineTesting
variable {U : Type*} [MeasurableSpace U]

structure Grid (n : ℕ) (L s : ℝ) (poly : Prop) where
  J : ℕ
  positive : 0<J
  scale : Fin J → ℝ
  pos : ∀ j,0<scale j
  upper : ∀ j,scale j≤1/4
  cut : ∀ j,6/scale j<s
  sep : ∀ i j,i<j → 96*scale j≤scale i
  many : L≤2048*J
  energy : ∀ j,L≤n*(scale j)^2
  polynomial : poly → (1024:ℝ)≤J ∧ 260≤Real.log n ∧ ∀ j,n*(scale j)^2≤Real.log n

noncomputable abbrev rate (n : ℕ) (L δ : ℝ) := (1/4096:ℝ)*Real.sqrt (L*Real.log (Real.exp 1/δ)/n)
theorem small_rate {n : ℕ} {s L : ℝ} (hn : 0<(n:ℝ)) (hs : 0<s) (hL : 0≤L)
    (h : L*s^2≤n) : rate n L (1/32) ≤ 1/(32*s) := by
  have hlog : Real.log (Real.exp 1/(1/32))≤32 := by
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp,one_div,Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<32)]
  have hraw := mul_le_mul_of_nonneg_left hlog (mul_nonneg hL (sq_nonneg s))
  have he : L*Real.log (Real.exp 1/(1/32))/n ≤ (128/s)^2 := by
    rw [div_le_iff₀ hn,div_pow,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hs)]
    nlinarith only [hraw,h,hn]
  have hh := Real.sqrt_le_iff.mpr ⟨(by positivity : 0≤128/s),he⟩
  unfold rate
  calc _ ≤ (1/4096:ℝ)*(128/s) := by gcongr
       _ = 1/(32*s) := by ring

theorem block_rate {n J : ℕ} {L m ρ : ℝ} (hn : 0<(n:ℝ)) (hJ : 0<(J:ℝ))
    (hL : 0≤L) (hr : 0<ρ) (hm : m≤n/J) (hmany : L≤2048*J) (henergy : L≤n*ρ^2) :
    rate n L (confidence m ρ) ≤ ρ/4 := by
  have h1 := mul_le_mul_of_nonneg_left hm hL
  have ht : L*m ≤ 2048*n := h1.trans (by rw [← mul_div_assoc,div_le_iff₀ hJ]; nlinarith only [mul_le_mul_of_nonneg_right hmany hn.le])
  have hl2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have he : L*Real.log (Real.exp 1/confidence m ρ)/n ≤ (1024*ρ)^2 := by
    rw [confidence_log,div_le_iff₀ hn]
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ρ),
      mul_le_mul_of_nonneg_left hl2 hL,henergy,mul_nonneg hn.le (sq_nonneg ρ)]
  have hh := Real.sqrt_le_iff.mpr ⟨(by positivity : 0≤1024*ρ),he⟩
  unfold rate; linarith only [hh]

theorem polynomial_confidence {n J : ℕ} {m ρ : ℝ} (hn : 0<(n:ℝ)) (hJ : (1024:ℝ)≤J)
    (hm : m≤n/J) (hm₀ : 0≤m) (hlog : 260≤Real.log n) (henergy : n*ρ^2≤Real.log n) :
    1/(n:ℝ) ≤ confidence m ρ := by
  have hj : 0<(J:ℝ) := by linarith
  have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hj).mp hm) (sq_nonneg ρ)
  have h' := mul_le_mul_of_nonneg_left hJ (mul_nonneg hm₀ (sq_nonneg ρ))
  have hl₂ := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have he : Real.log (Real.exp 1/confidence m ρ) ≤ Real.log n := by
    rw [confidence_log]; nlinarith only [h,h',hl₂,hlog,henergy]
  have hd := (confidence_bounds (ρ:=ρ) hm₀).1
  rw [Real.log_le_log_iff (by positivity) hn,div_le_iff₀ hd] at he
  exact (div_le_iff₀ hn).mpr (by linarith only [he,Real.add_one_le_exp (1:ℝ)])

namespace Prescription
variable (p : Prescription U)
theorem calibrated (ν : Measure U) [IsProbabilityMeasure ν] {n : ℕ} {L s : ℝ} {poly : Prop}
    (hn : (32:ℝ)≤n) (hL : 0≤L) (hs : 1≤s) (hs₂ : L*s^2≤n) (g : Grid n L s poly) :
    ∃ (q : Bias) (δ : ℝ), |q.val|≤1/4 ∧ 0<δ ∧ δ≤1/16 ∧ (poly → 1/(n:ℝ)≤δ) ∧
      δ < (ν.prod (iid q n)).real {y | rate n L δ ≤ excessRisk (Icc 0 1) (signLaw q) (sampleLoss 1) (p.output n y)} := by
  have hn' : 0<(n:ℝ) := by linarith
  have hs' : 0<s := by linarith
  rcases lt_or_ge (ν.real (active p.γ n s)) (1/2) with hE|hE
  · obtain ⟨q,hq,h⟩ := p.small_total_excess ν n hs hE
    refine ⟨q,1/32,?_,by norm_num,by norm_num,fun _ ↦ one_div_le_one_div_of_le (by norm_num) hn,?_⟩
    · rw [hq,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    · exact (show (1/32:ℝ)<1/14 by norm_num).trans_le (h.trans (measureReal_mono (fun _ hy ↦
        (small_rate hn' hs' hL hs₂).trans hy)))
  · obtain ⟨j,hm⟩ := select_expected ν p.γ p.γ_meas g.positive n s g.scale g.pos g.sep
    let r : Bias := ⟨g.scale j,⟨by linarith [g.pos j],by linarith [g.upper j]⟩⟩
    have hr : 0<r.val := g.pos j
    let m := ∫ u,blockLength p.γ n s r.val hr u ∂ν
    have hm₀ : 0≤m := integral_nonneg fun u ↦ (length_range p.γ n s _ hr u).1
    have hd := confidence_bounds (ρ:=r.val) hm₀
    have h := p.true_block_event ν n s r hr (g.upper j) (g.cut j) hE
    have hb := block_rate hn' (Nat.cast_pos.mpr g.positive) hL hr hm g.many (g.energy j)
    refine ⟨r,confidence m r.val,(abs_of_pos hr).le.trans (g.upper j),hd.1,hd.2,?_,?_⟩
    · intro hp
      exact polynomial_confidence hn' (g.polynomial hp).1 hm hm₀ (g.polynomial hp).2.1 ((g.polynomial hp).2.2 j)
    · apply (show confidence m r.val < 2*confidence m r.val by linarith only [hd.1]).trans_le
      apply h.trans (measureReal_mono ?_)
      intro y hy
      change 1/4 ≤ p.output n y at hy
      change _ ≤ excessRisk _ _ _ _
      rw [excess_eq zero_le_one zero_le_one,ite_eq_left hr.le,one_mul]
      exact hb.trans (by nlinarith only [mul_le_mul_of_nonneg_left hy hr.le])
end Prescription
end LastIterate.Schedules
