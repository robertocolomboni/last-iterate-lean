module
public import LastIterate.Scalar.EnvelopeMap

/-! The samplewise 5h² estimate at any floor, without assuming the
sample loss is minimized there. -/
@[expose] public section
namespace LastIterate.Scalar
open Set
variable {a b η L : ℝ} {f : ℝ → ℝ}

def slice (hf : ContinuousOn f (Icc a b)) : C(Ivl a b,ℝ) :=
  ⟨fun x ↦ f x,continuousOn_iff_continuous_domRestrict.mp hf⟩

theorem allowed_nonempty (hc : ConvexOn ℝ (Icc a b) f) (hl : LipschitzOnWith L.toNNReal f (Icc a b))
    (hL : 0≤L) (hη : 0<η) (y : Ivl a b) :
    ∃ v, Allowed η (η*L) (slice hl.continuousOn) y v := by
  let o : ProxObjective (Icc a b) f := ⟨⟨y,y.2⟩,isClosed_Icc,hc,⟨_,hl⟩⟩
  let v := o.prox η hη y
  have h := o.prox_spec hη y
  have hmod : ProximalModelStep (Icc a b) η L y v f f := by
    refine ⟨y.2,h.1,hc,h.2,?_⟩; intro w hw
    have hh := (le_abs_self _).trans (hl.dist_le_mul _ y.2 _ hw)
    rw [Real.coe_toNNReal L hL,dist_comm (y:ℝ),dist_eq_norm] at hh
    exact ⟨by linarith,le_rfl⟩
  refine ⟨⟨v,h.1⟩,fun u ↦ ?_⟩
  change 2*η*(f y-f u) ≤ ((y:ℝ)-u)^2 - (v-u)^2 + (η*L)^2
  simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using (one_step hη hmod u.2)

theorem allowed_length {h : ℝ} (hh : 0≤h) {g : C(Ivl a b,ℝ)} {y v : Ivl a b} (hv : Allowed η h g y v) :
    |(v:ℝ)-y|≤h := by
  have hstep := hv y
  simp only [sub_self,mul_zero,zero_pow (by decide : 2≠0),zero_sub] at hstep
  rw [abs_le]; constructor <;> nlinarith

/-- Joint measurability, monotonicity and attainment concern one and the
same supremum, with the maximum taken over all samples' allowed moves. -/
theorem comparison_map {Z : Type*} [MeasurableSpace Z] (p : Ivl a b) (η : ℝ)
    (g : Z → C(Ivl a b,ℝ)) (h : Z → ℝ) (hg : ∀ v, Measurable (fun z ↦ g z v)) (hh : Measurable h) :
    Measurable (fun t : Ivl a b × Z ↦ upper p η (g t.2,h t.2,t.1)) ∧
    (∀ z, Monotone (fun x ↦ upper p η (g z,h z,x))) ∧
    ∀ z x, IsGreatest (candidates p η (g z,h z,x)) (upper p η (g z,h z,x)) :=
  ⟨upper_joint p η g h hg hh,fun _ ↦ upper_monotone ..,fun _ _ ↦ upper_greatest ..⟩

theorem squared_error {x y p h : ℝ} (hh : 0≤h) (hy : p-h≤y) (hxy : y≤x) :
    (y-p)^2-(x-p)^2+2*h*(x-y) ≤ 4*h^2 := by
  have he : (y-p)^2-(x-p)^2+2*h*(x-y) = (y-p-h)^2-(x-p-h)^2 := by ring
  rw [he]
  by_cases hnear : y ≤ p+h
  · nlinarith only [sq_nonneg (x-p-h),
      mul_nonneg (by linarith : 0≤2*h+(y-p-h)) (by linarith : 0≤2*h-(y-p-h))]
  · nlinarith only [sq_nonneg h,mul_nonneg (by linarith : 0≤(x-p-h)-(y-p-h))
        (by linarith : 0≤(x-p-h)+(y-p-h))]

theorem upper_one_step (hc : ConvexOn ℝ (Icc a b) f) (hl : LipschitzOnWith L.toNNReal f (Icc a b))
    (hL : 0≤L) (hη : 0<η) (p x : Ivl a b) :
    2*η*(f x-f p) ≤ ((x:ℝ)-p)^2 -
      (upper p η (slice hl.continuousOn,η*L,x)-(p:ℝ))^2 + 5*(η*L)^2 := by
  let d : Data a b := (slice hl.continuousOn,η*L,x)
  change _ ≤ _ - (upper p η d - (p:ℝ))^2 + _
  have hpos := mul_nonneg hη.le hL
  by_cases he : upper p η d=(p:ℝ)
  · obtain ⟨v,hv⟩ := allowed_nonempty hc hl hL hη x
    have h := hv p
    change 2*η*(f x-f p) ≤ _ at h
    rw [he,sub_self]; nlinarith only [h,sq_nonneg ((v:ℝ)-p),sq_nonneg (η*L)]
  · obtain ⟨y,v,hy,hv,hv'⟩ := (upper_spec p η d).2.2.resolve_left he
    have htest := hv p
    change 2*η*(f y-f p) ≤ ((y:ℝ)-p)^2-((v:ℝ)-p)^2+(η*L)^2 at htest
    have hclose := allowed_length hpos hv
    have hup := (upper_spec p η d).1
    have hyx : (y:ℝ)≤x := hy
    have hp' : (p:ℝ)-η*L ≤ y := by linarith only [hup,hv',(abs_le.mp hclose).2]
    have hcost := (le_abs_self _).trans (hl.dist_le_mul _ x.2 _ y.2)
    rw [Real.coe_toNNReal L hL,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hyx)] at hcost
    rw [← hv']
    nlinarith only [htest,squared_error hpos hp' hyx,mul_le_mul_of_nonneg_left hcost hη.le]

end LastIterate.Scalar
