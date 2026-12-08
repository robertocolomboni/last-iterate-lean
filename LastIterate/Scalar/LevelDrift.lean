module
public import LastIterate.Scalar.MomentLoss

/-! Raising the floor cuts the very same candidate sup from below. This
gives the manuscript's drift at every level (including possible overshoot
when the current state is below the test level). -/
@[expose] public section
namespace LastIterate.Scalar
open Set MeasureTheory Filter
open scoped Topology
variable {a b η : ℝ}

theorem upper_floor_max (u v : Ivl a b) (huv : u≤v) (d : Data a b) :
    upper v η d = max (v:ℝ) (upper u η d) := by
  have hv := upper_greatest v η d
  have hu := upper_greatest u η d
  apply le_antisymm
  · rcases hv.1 with h|h
    · rw [h]; exact le_max_left .. 
    · exact (hu.2 (.inr h)).trans (le_max_right ..)
  · refine max_le (hv.2 (.inl rfl)) ?_
    rcases hu.1 with h|h
    · rw [h]; exact le_trans (show (u:ℝ)≤v from huv) (hv.2 (.inl rfl))
    · exact hv.2 (.inr h)

theorem upper_from_above (p x : Ivl a b) (f : C(Ivl a b,ℝ)) (h η : ℝ)
    (s : ℕ → Ivl a b) (hs : ∀ n,x≤s n) (hlim : Tendsto s atTop (𝓝 x)) :
    Tendsto (fun n ↦ upper p η (f,h,s n)) atTop (𝓝 (upper p η (f,h,x))) := by
  apply tendsto_order.mpr; constructor
  · intro c hc
    exact .of_forall fun n ↦ hc.trans_le (upper_monotone p η h f (hs n))
  · intro c hc
    have hh : Tendsto (fun n ↦ (f,h,s n) : ℕ → Data a b) atTop (𝓝 (f,h,x)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim)
    exact hh ((upper_semicontinuous p η (f,h,x)) c hc)

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {loss : ℝ → Z → ℝ} {L : Z → ℝ}
namespace MomentLoss
variable (l : MomentLoss a b μ loss L)

theorem bounded_increment (hη : 0<η) (u x : Ivl a b) (hux : u≤x) (z : Z) :
    (l.map η u x z : ℝ) ≤ x+η*L z := by
  rcases (upper_spec u η (slice (l.lip z).continuousOn,η*L z,x)).2.2 with h|⟨y,v,hy,hv,he⟩
  · change upper u η _ ≤ _
    rw [h]; linarith only [show (u:ℝ)≤x from hux,mul_nonneg hη.le (l.nonneg z)]
  · have hh := (abs_le.mp (allowed_length (mul_nonneg hη.le (l.nonneg z)) hv)).2
    change upper u η _ ≤ _; rw [← he]
    linarith only [show (y:ℝ)≤x from hy,hh]

theorem level_drift {G : ℝ} (hη : 0<η) (u v x : Ivl a b) (huv : u≤v) (hux : u≤x) (z : Z) (hb : L z≤G) :
    (if v≤x then 2*η*(loss x z-loss v z) else 0) ≤
    (max ((x:ℝ)-v) 0)^2 - (max ((l.map η u x z:ℝ)-v) 0)^2 +
      (if (v:ℝ)-η*G≤x then 5*(η*G)^2 else 0) := by
  have hg := mul_nonneg hη.le ((l.nonneg z).trans hb)
  have hsmall := mul_nonneg hη.le (l.nonneg z)
  have hh := mul_le_mul_of_nonneg_left hb hη.le
  have hm := l.bounded_increment hη u x hux z
  by_cases hx : v≤x
  · have hv : (v:ℝ)-η*G≤x := by linarith only [hg,show (v:ℝ)≤x from hx]
    simp only [hx,hv,↓reduceIte,max_eq_left (sub_nonneg.mpr (show (v:ℝ)≤x from hx))]
    have e := upper_floor_max (η:=η) u v huv (slice (l.lip z).continuousOn,η*L z,x)
    change (l.map η v x z:ℝ)=max (v:ℝ) (l.map η u x z:ℝ) at e
    have hd := l.map_descent hη v x z
    have he : (l.map η v x z:ℝ)-v = max ((l.map η u x z:ℝ)-v) 0 := by
      rw [e]; rcases le_total (v:ℝ) (l.map η u x z:ℝ) with hc|hc
      · rw [max_eq_right hc,max_eq_left (sub_nonneg.mpr hc)]
      · rw [max_eq_left hc,max_eq_right (sub_nonpos.mpr hc),sub_self]
    rw [he] at hd
    nlinarith only [hd,sq_le_sq' (by linarith : -(η*G)≤η*L z) hh]
  · simp only [hx,↓reduceIte,max_eq_right (sub_nonpos.mpr (show (x:ℝ)≤v from le_of_not_ge hx))]
    by_cases hc : (v:ℝ)-η*G≤x
    · simp only [hc,↓reduceIte]
      have hmax : max ((l.map η u x z:ℝ)-v) 0 ≤ η*G :=
        max_le (by linarith only [hm,hh,show (x:ℝ)≤v from le_of_not_ge hx]) hg
      have hs := sq_le_sq' ((neg_nonpos.mpr hg).trans (le_max_right ..)) hmax
      nlinarith only [hs,sq_nonneg (η*G)]
    · simp only [hc,↓reduceIte,max_eq_right (by linarith only [hm,hh,lt_of_not_ge hc] : (l.map η u x z:ℝ)-v≤0)]
      norm_num

end MomentLoss
end LastIterate.Scalar
