module
public import LastIterate.Cross.TailMean

/-! Integrate the refined recursion with its distinct strict/closed
tails. A prefactor 1/16 on the old tail remains 1/4 after dilation by 4,
so it can be moved to the left. No continuity of the learner law is used. -/
@[expose] public section
namespace LastIterate.Refinement
open MeasureTheory Set Real Filter
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
theorem closed_tail_integrable (hi : Integrable X P) (hn : 0≤ᵐ[P] X) :
    IntegrableOn (fun t ↦ P.real {w | t≤X w}) (Ioi 0) := by
  have hm : Antitone (fun t : ℝ ↦ P.real {w | t≤X w}) :=
    fun _ _ h ↦ measureReal_mono (fun _ hw ↦ h.trans hw)
  refine ⟨hm.measurable.aestronglyMeasurable,?_⟩
  change (∫⁻ t in Ioi 0,‖P.real {w | t≤X w}‖ₑ)<⊤
  have he (t : ℝ) : ‖P.real {w | t≤X w}‖ₑ = P {w | t≤X w} := by
    rw [Real.eNorm_eq_ofReal measureReal_nonneg,ofReal_measureReal (measure_ne_top P _)]
  simp_rw [he]
  rw [← lintegral_eq_lintegral_meas_le P hn hi.aemeasurable]
  exact hi.lintegral_lt_top
theorem strict_tail_integrable (hi : Integrable X P) (hn : 0≤ᵐ[P] X) :
    IntegrableOn (fun t ↦ P.real {w | t<X w}) (Ioi 0) := by
  have hm : Antitone (fun t : ℝ ↦ P.real {w | t<X w}) :=
    fun _ _ h ↦ measureReal_mono (fun _ hw ↦ h.trans_lt hw)
  apply (closed_tail_integrable hi hn).mono' hm.measurable.aestronglyMeasurable
  exact .of_forall fun t ↦ by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]; exact measureReal_mono (fun w hw ↦ (show t<X w from hw).le)

theorem absorb_scaled_tail (hi : Integrable X P) (hn : 0≤ᵐ[P] X) {S B : ℝ} (hS : 0<S)
    (htail : ∀ t : ℝ,1<t →
      P.real {w | 4*(S*t)<X w}≤P.real {w | S*t≤X w}/16+B*t^(-(3/2):ℝ)) :
    (∫ w,X w ∂P) ≤ 8*(1+2*B)*S := by
  let Y := fun w ↦ X w/S
  let Z := fun w ↦ Y w/4
  have hy : Integrable Y P := hi.div_const _
  have hz : Integrable Z P := hy.div_const _
  have hyn : 0≤ᵐ[P] Y := hn.mono fun _ h ↦ div_nonneg h hS.le
  have hzn : 0≤ᵐ[P] Z := hyn.mono fun _ h ↦ div_nonneg h (by norm_num)
  let f := fun t : ℝ ↦ P.real {w | t≤Y w}
  let g := fun t : ℝ ↦ P.real {w | t<Z w}
  have hfi : IntegrableOn f (Ioi 0) := closed_tail_integrable hy hyn
  have hgi : IntegrableOn g (Ioi 0) := strict_tail_integrable hz hzn
  have hsub : Ioi (1:ℝ)⊆Ioi 0 := Ioi_subset_Ioi (by norm_num)
  have hf₁ := hfi.mono_set hsub
  have hg₁ := hgi.mono_set hsub
  have hg₀ : IntegrableOn g (Ioc (0:ℝ) 1) := hgi.mono_set (fun _ hx ↦ hx.1)
  have hshort : (∫ t in Ioc (0:ℝ) 1,g t) ≤ 1 := by
    apply (integral_mono_of_nonneg (.of_forall fun _ ↦ measureReal_nonneg) (g:=fun _ ↦ (1:ℝ))
      (integrableOn_const (by simp [Real.volume_Ioc])) (.of_forall fun _ ↦ measureReal_le_one)).trans_eq
    simp
  have hpower : IntegrableOn (fun t : ℝ ↦ t^(-(3/2):ℝ)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hval : (∫ t : ℝ in Ioi 1,t^(-(3/2):ℝ))=2 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one];norm_num
  have hlarge : (∫ t in Ioi (1:ℝ),g t) ≤ (∫ t in Ioi (1:ℝ),f t)/16+2*B := by
    have hh : ∀ᵐ t ∂volume.restrict (Ioi (1:ℝ)), g t ≤ f t/16+B*t^(-(3/2):ℝ) := by
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioi] with t ht
      have h₁ : {w | t<Z w}={w | 4*(S*t)<X w} := by
        ext w; change t<X w/S/4 ↔ _; rw [lt_div_iff₀ (by norm_num : (0:ℝ)<4),lt_div_iff₀ hS]; ring_nf; rfl
      have h₂ : {w | t≤Y w}={w | S*t≤X w} := by ext w;change t≤X w/S ↔ S*t≤X w; rw [le_div_iff₀ hS,mul_comm t]
      simpa only [g,f,h₁,h₂] using htail t ht
    apply (integral_mono_ae hg₁ ((hf₁.div_const 16).add (hpower.const_mul B)) hh).trans_eq
    change (∫ t in Ioi (1:ℝ),f t/16+B*t^(-(3/2):ℝ))=_
    rw [integral_add (hf₁.div_const _) (hpower.const_mul _),integral_div,integral_const_mul,hval];ring
  have hlong := setIntegral_mono_set hfi (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall hsub)
  have hye : (∫ t in Ioi (0:ℝ),f t)=(∫ w,Y w ∂P) := (hy.integral_eq_integral_meas_le hyn).symm
  have hze : (∫ w,Z w ∂P) = (∫ t in Ioc (0:ℝ) 1,g t)+(∫ t in Ioi (1:ℝ),g t) := by
    rw [←setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg₀ hg₁,Ioc_union_Ioi_eq_Ioi (by norm_num)]
    exact hz.integral_eq_integral_meas_lt hzn
  rw [hye] at hlong
  have h₁ : (∫ w,Y w ∂P)/4 ≤ 1+ (∫ w,Y w ∂P)/16+2*B := by
    change (∫ w,Y w/4 ∂P)=_ at hze
    rw [integral_div] at hze; linarith
  have h₂ : 0≤∫ w,Y w ∂P := integral_nonneg_of_ae hyn
  have h₃ : (∫ w,Y w ∂P)≤8*(1+2*B) := by linarith
  change (∫ w,X w/S ∂P)≤_ at h₃
  rw [integral_div] at h₃
  exact (div_le_iff₀ hS).mp h₃

end LastIterate.Refinement
