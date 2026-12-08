module
public import LastIterate.Refinement.EnvelopeBridge
/-! Conditional second moment of an actual envelope increment across any
number of halvings; the moment premise holds only on the grid-opening
event. Grid acceptance never enters. -/
public section
namespace LastIterate.Refinement
open Set Real Finset MeasureTheory Filter
open scoped BigOperators
variable {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ}

theorem halfGap_cap (o : ProxObjective H F) (hLip : ∀ x∈H,∀ y∈H,|F x-F y|≤‖x-y‖)
    {b : ℝ} (hb : 0<b) {x : Euc d} (hx : x∈H) : (halfGap o b hb x)^2≤b^2 := by
  have he := moreau_halving o hb x
  have hr := prox_cap o hLip hb hx
  have hlow : 0≤o.proxDisplacement b x := by rw [o.proxDisplacement_eq hb]; positivity
  have hs := pow_le_pow_left₀ hlow hr 2
  have h₀ : 0≤halfGap o b hb x := he.1
  exact pow_le_pow_left₀ h₀ (he.2.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith only [hs,sq_nonneg b]))) 2

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
theorem envelope_window_moment (o : ProxObjective H F) (hLip : ∀ x∈H,∀ y∈H,|F x-F y|≤‖x-y‖)
    (X : ℕ → Ω → Euc d) {n k : ℕ} (hkn : k≤n) (hm : Measurable (X n)) (hx : ∀ w,X n w∈H)
    {m : MeasurableSpace Ω} (hmle : m≤mΩ) (E : Set Ω) (K : ℝ)
    (hRi : ∀ j,0<j → j≤k → Integrable (fun w ↦ (rowRadius o X n j w)^4/(j:ℝ)^2) P)
    (hR : ∀ j,0<j → j≤k → ∀ᵐ w ∂P,w∈E → P[fun v ↦ (rowRadius o X n j v)^4/(j:ℝ)^2 | m] w≤K)
    {a b : ℝ} (hb : 0<b) (hab : a≤b) (hbk : b≤k) (t : ℕ) (ha : halfScale b t≤a) :
    let Δ w := moreau o a ((halfScale_pos hb t).trans_le ha) (X n w)-moreau o b hb (X n w)
    Integrable (fun w ↦ (Δ w)^2) P ∧ ∀ᵐ w ∂P,w∈E → P[fun u ↦ (Δ u)^2 | m] w≤(t:ℝ)^2*max 1 K := by
  intro Δ
  let := mΩ
  let q j := halfScale b j
  let S j w := halfGap o (q j) (halfScale_pos hb j) (X n w)
  let V j w := (S j w)^2
  have hg j : Measurable (S j) := ((moreau_continuous o (half_pos (halfScale_pos hb j))).measurable.comp hm).sub
    ((moreau_continuous o (halfScale_pos hb j)).measurable.comp hm)
  have hi j : Integrable (V j) P := by
    apply (integrable_const (q j^2)).mono' ((hg j).pow_const (2:ℕ)).aestronglyMeasurable
    exact .of_forall (fun w ↦ by simpa [V,Real.norm_of_nonneg (sq_nonneg _)] using halfGap_cap o hLip (halfScale_pos hb j) (hx w))
  have hc j : ∀ᵐ w ∂P,w∈E → P[V j | m] w ≤ max 1 K := by
    have hq : q j≤k := (halfScale_le hb.le j).trans hbk
    by_cases h : 1≤q j
    · let l := ⌈q j⌉₊
      have hl : 0<l := Nat.cast_pos.mp ((halfScale_pos hb j).trans_le (Nat.le_ceil _))
      have hlk : l≤k := Nat.ceil_le.mpr hq
      have hz := condExp_mono (m:=m) (hi j) (hRi l hl hlk)
        (.of_forall (fun w ↦ halfGap_sq_large o X w h (hq.trans (Nat.cast_le.mpr hkn))))
      filter_upwards [hz,hR l hl hlk] with w h1 h2; intro hh; exact h1.trans ((h2 hh).trans (le_max_right ..))
    · have hz := condExp_mono (m:=m) (hi j) (integrable_const 1)
        (.of_forall fun w ↦ halfGap_sq_small o hLip (halfScale_pos hb j) (le_of_not_ge h) (hx w))
      rw [condExp_const hmle] at hz
      exact hz.mono fun w hw _ ↦ hw.trans (le_max_left ..)
  have he w : Δ w^2 ≤ (t:ℝ)*∑ j∈range t,V j w := by
    have h := bridge_halvings o hb t ha hab (X n w)
    exact (pow_le_pow_left₀ h.1 h.2 2).trans (by simpa using (sum_mul_sq_le_sq_mul_sq (range t) (fun _ ↦ (1:ℝ)) (fun j ↦ S j w)))
  have hΔm : Measurable Δ := ((moreau_continuous o ((halfScale_pos hb t).trans_le ha)).measurable.comp hm).sub
    ((moreau_continuous o hb).measurable.comp hm)
  have hsum := integrable_finsetSum' (range t) (fun j _ ↦ hi j)
  have hΔ : Integrable (fun w ↦ Δ w^2) P := ((hsum.smul (t:ℝ))).mono' (hΔm.pow_const (2:ℕ)).aestronglyMeasurable
    (.of_forall (fun w ↦ by simpa [Finset.sum_apply,Real.norm_of_nonneg (sq_nonneg _)] using he w))
  refine ⟨hΔ,?_⟩
  have hz := condExp_mono (m:=m) hΔ (hsum.smul (t:ℝ)) (.of_forall (fun w ↦ by simpa [Finset.sum_apply] using he w))
  filter_upwards [hz,condExp_smul (μ:=P) (t:ℝ) (∑ j∈range t,V j) m,condExp_finsetSum (fun j (_ : j∈range t) ↦ hi j) m,
    ae_all_iff.mpr hc] with w h1 e1 e2 hall
  intro hh
  rw [e1,Pi.smul_apply,smul_eq_mul,e2,Finset.sum_apply] at h1
  have hx := sum_le_sum (s:=range t) (fun j _ ↦ hall j hh)
  simpa [sq,mul_assoc] using h1.trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg t : (0:ℝ)≤t))
end LastIterate.Refinement
