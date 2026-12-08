module
public import LastIterate.Spectral.ClipScale
public import LastIterate.Spectral.Stopped
/-! Diameter-two supplement to the signed cut: cap the effective window
at eta^-2, keeping the true floor for the retained learner updates. -/
public section
namespace LastIterate.Spectral
open Real Set MeasureTheory Filter ProbabilityTheory Refinement
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
@[expose] noncomputable def clipProfile (d : ℕ) (a l : ℝ) : ℝ := profile d (log (1+a/l))
theorem clip_profile_mono {d : ℕ} (hd : 0<d) {a b l : ℝ} (hl : 0<l) (ha : 0≤a) (hab : a≤b) :
    clipProfile d a l≤clipProfile d b l := by
  apply profile_mono (Nat.cast_pos.mpr hd) (log_nonneg (le_add_of_nonneg_right (div_nonneg ha hl.le)))
  exact log_le_log (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg ha hl.le)) (add_le_add_right (div_le_div_of_nonneg_right hab hl.le) 1)

omit mΩ [IsProbabilityMeasure μ] in
theorem diameter_test (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hD : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    {u : Euc d} (hu : u∈H) (hmin : IsMinOn (populationRisk μ loss) H u)
    (W : ℕ → Ω → H) (s : ℕ) {l : ℕ} (hl : 0<l) (w : Ω) :
    populationRisk μ loss u≤value o η W s l w ∧ value o η W s l w≤populationRisk μ loss u+2/(η*l) := by
  have hpara := mul_pos hη (Nat.cast_pos.mpr hl : 0<(l:ℝ))
  simp only [value,envelopeAt,dite_eq_left hpara]
  have ht := moreau_test o hpara (W s w) hu
  have hd := hD _ (W s w).2 _ hu
  constructor
  · exact (isMinOn_iff.mp hmin _ (o.prox_spec hpara _).1).trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity)))
  · apply ht.trans (add_le_add (le_refl _) _)
    calc
      _ ≤ 2^2/(2*(η*(l:ℝ))) := div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by positivity)
      _ = _ := by field_simp

theorem bounded_fixed (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hd : 0<d) (hD : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    {s h l : ℕ} (hh : 0<h) (hl : 0<l) (hn : s+h≤n) :
    ∀ᵐ w ∂P,P[value o η W (s+h) l|run.filtration s] w-value o η W s (h+l) w≤
      η*(cutConstant+32)*clipProfile d (min (h:ℝ) (clipScale η)) l := by
  let F := run.filtration
  let V := value o η W
  have hd' : (1:ℝ)≤d := Nat.one_le_cast.mpr hd
  have hl' : 0<(l:ℝ) := Nat.cast_pos.mpr hl
  have hh' : 0<(h:ℝ) := Nat.cast_pos.mpr hh
  have gpos {x : ℝ} (hx : 0≤x) : 0≤clipProfile d x l := (profile_pos_le (Nat.cast_pos.mpr hd)
    (log_nonneg (le_add_of_nonneg_right (div_nonneg hx hl'.le)))).1
  have hid a : log (((a+l:ℕ):ℝ)/l)=log (1+(a:ℝ)/l) := by rw [Nat.cast_add,add_div,div_self hl'.ne',add_comm]
  by_cases hshort : (h:ℝ)≤clipScale η
  · have hx := spectral_fixed run p o hη hd hh hl hn
    rw [min_eq_left hshort]
    rw [hid h] at hx
    exact hx.mono fun w hw ↦ hw.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : cutConstant≤cutConstant+32) hη.le) (gpos hh'.le))
  rw [min_eq_right (le_of_not_ge hshort)]
  let b := clipScale η
  let G := clipProfile d b l
  have hG : 0≤G := gpos (clip_nonneg η)
  have hb : 0<b := clip_pos hη
  have comp := Metric.isCompact_iff_isClosed_bounded.mpr ⟨o.closed,Metric.isBounded_iff.mpr
    ⟨2,fun x hx y hy ↦ by simpa only [dist_eq_norm] using hD x hx y hy⟩⟩
  obtain ⟨u,hu,hmin⟩ := comp.exists_isMinOn o.nonempty (p.lipschitzOnWith zero_le_one).continuousOn
  let star := populationRisk μ loss u
  have hlow w : star≤V s (h+l) w := (diameter_test o hη hD hu hmin W s (by omega) w).1
  have hupper t a (ht : t≤n) (ha : 0<a) : ∀ᵐ w ∂P,P[V t a|F s] w≤star+2/(η*a) := by
    have he := condExp_mono (m:=F s) (value_integrable run p o hη ht ha) (integrable_const (star+2/(η*a)))
      (.of_forall fun w ↦ (diameter_test o hη hD hu hmin W t ha w).2)
    rw [condExp_const (F.le s)] at he;exact he
  by_cases he : η≤1
  · let m := clipLag η
    have ⟨hm,hmb,hm₂⟩ := clip_floor hη he
    change 0<m at hm;change (m:ℝ)≤b at hmb
    have hmh : m≤h := by exact_mod_cast hmb.trans (le_of_not_ge hshort)
    have hm' : 0<(m:ℝ) := Nat.cast_pos.mpr hm
    let t := s+h-m
    have ht : t+m=s+h := by dsimp [t];omega
    have hz := spectral_fixed run p o hη hd (s:=t) (h:=m) (l:=l) hm hl (ht ▸ hn)
    rw [ht,hid m] at hz
    have hrest := tower_add F (show s≤t by dsimp [t];omega) (value_integrable run p o hη (show t≤n by omega) (show 0<m+l by omega)) _ hz
    have hlG := clip_profile_mono hd hl' hm'.le hmb
    have hc := test_charge hη hl' hm' hm₂
    have ha := clip_profile hd' (div_nonneg hm'.le hl'.le)
    change min 1 ((m:ℝ)/l)≤8*(clipProfile d m l) at ha
    have hcost : 2/(η*(m+l:ℕ))≤32*η*G := by
      rw [Nat.cast_add,add_comm (m:ℝ)]
      refine hc.trans ((mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left hlG (by norm_num))) (by positivity : 0≤4*η)).trans_eq ?_)
      dsimp [G];ring
    filter_upwards [hrest,hupper t (m+l) (by omega) (by omega)] with w hrem he'
    have hl' := hlow w
    change P[V (s+h) l|F s] w-P[V t (m+l)|F s] w≤η*cutConstant*(clipProfile d m l) at hrem
    change P[V (s+h) l|F s] w-V s (h+l) w≤η*(cutConstant+32)*G
    change clipProfile d m l≤G at hlG
    linarith only [hrem,he',hl',hcost,mul_le_mul_of_nonneg_left hlG (mul_nonneg hη.le cut_pos.le)]
  · have hη₁ := lt_of_not_ge he
    have h₁ : b≤1 := (div_le_one (sq_pos_of_pos hη)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hη₁.le hη.le,hη₁.le])
    have hx : b/l≤1 := (div_le_one hl').mpr (h₁.trans (Nat.one_le_cast.mpr hl))
    have ha := clip_profile hd' (div_nonneg hb.le hl'.le)
    rw [min_eq_right hx] at ha
    change b/l≤8*G at ha
    have hc : 2/(η*l)=2*η*(b/l) := by dsimp [b,clipScale];field_simp
    filter_upwards [hupper (s+h) l hn hl] with w he
    rw [hc] at he
    have hu' := mul_le_mul_of_nonneg_left ha (by positivity : 0≤2*η)
    change P[V (s+h) l|F s] w-V s (h+l) w≤η*(cutConstant+32)*G
    nlinarith only [he,hlow w,hu',mul_nonneg hη.le hG,mul_nonneg (mul_nonneg hη.le cut_pos.le) hG]

theorem spectral_bounded (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hd : 0<d) (hD : ∀ x∈H,∀ y∈H,‖x-y‖≤2)
    (σ h l : Ω → ℕ) (hσ : IsStoppingTime run.filtration (fun w ↦ (σ w:WithTop ℕ)))
    (hm : Measurable[hσ.measurableSpace] h) (lm : Measurable[hσ.measurableSpace] l)
    (hh : ∀ w,0<h w) (hl : ∀ w,0<l w) (hn : ∀ w,σ w+h w≤n) :
    ∀ᵐ w ∂P,P[fun u ↦ value o η W (σ u+h u) (l u) u-value o η W (σ u) (h u+l u) u|hσ.measurableSpace] w≤
      η*(cutConstant+32)*profile d (log (1+min (h w:ℝ) (1/η^2)/l w)) :=
  stopped_from_fixed run p o hη (fun _ b a ↦ η*(cutConstant+32)*clipProfile d (min (b:ℝ) (clipScale η)) a)
    (fun _ _ _ ↦ bounded_fixed run p o hη hd hD) σ h l hσ hm lm hh hl hn
end LastIterate.Spectral
