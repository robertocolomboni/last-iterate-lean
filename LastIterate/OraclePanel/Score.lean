module
public import LastIterate.Panel.LocalPath
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
/-! The coupled stochastic-oracle score in physical dimension d+k. No
bound is imposed on the nonnegative slacks: first moments suffice. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped RealInnerProductSpace BigOperators
variable {d k : ℕ}
abbrev Packet (d k : ℕ) := RowVector d × (Fin k → ℝ)

structure LawSpec (ν : Measure (Packet d k)) (g : RowVector d) (m : Fin k → ℝ) : Prop where
  slope_cap : ∀ᵐ a ∂ν,‖a.1‖≤1
  slack_pos : ∀ᵐ a ∂ν,∀ i,0≤a.2 i
  slack_integrable : ∀ i, Integrable (fun a ↦ a.2 i) ν
  mean_slope : ∫ a,a.1 ∂ν=g
  mean_slack : ∀ i, ∫ a,a.2 i ∂ν=m i

noncomputable def centered (g : RowVector d) (m : Fin k → ℝ) (a : Packet d k) : RowVector (d+k) :=
  panelPack (a.1-g) (fun i ↦ m i-a.2 i)
noncomputable def cap (g : RowVector d) (m : Fin k → ℝ) (p : RowVector d) (β : Fin k → ℝ) : ℝ :=
  ‖p‖+max 0 (∑ i,β i*m i-⟪p,g⟫)

theorem centered_measurable (g : RowVector d) (m : Fin k → ℝ) : Measurable (centered g m) :=
  measurable_panelPack (measurable_fst.sub measurable_const) (fun i ↦ measurable_const.sub ((measurable_pi_apply i).comp measurable_snd))

theorem score_identity (g : RowVector d) (m : Fin k → ℝ) (p : RowVector d) (β : Fin k → ℝ) (a : Packet d k) :
    ⟪panelPack p β,centered g m a⟫=(⟪p,a.1⟫-∑ i,β i*a.2 i)-(⟪p,g⟫-∑ i,β i*m i) := by
  rw [centered,panelPack_inner,inner_sub_right]
  simp_rw [mul_sub,Finset.sum_sub_distrib];ring

theorem fresh_cap (g : RowVector d) (m : Fin k → ℝ) (p : RowVector d) (β : Fin k → ℝ)
    (hb : ∀ i,0≤β i) (a : Packet d k) (ha : ‖a.1‖≤1) (hs : ∀ i,0≤a.2 i) :
    ⟪panelPack p β,centered g m a⟫≤cap g m p β := by
  have hc := (real_inner_le_norm p a.1).trans (mul_le_of_le_one_right (norm_nonneg p) ha)
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ ↦ mul_nonneg (hb i) (hs i))
  rw [score_identity,cap]
  linarith only [hc,hn,le_max_right 0 ((∑ i,β i*m i)-⟪p,g⟫)]

theorem plane_identity (g : RowVector d) (b : ℝ) (F : RowVector d → ℝ) (w : Fin k → RowVector d) (x : RowVector d)
    (β : Fin k → ℝ) (hβ : ∑ i,β i=1) :
    ⟪x-∑ i,β i • w i,g⟫-∑ i,β i*(F (w i)-(b+⟪w i,g⟫))=b+⟪x,g⟫-∑ i,β i*F (w i) := by
  simp only [inner_sub_left,sum_inner,real_inner_smul_left,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,hβ,one_mul]
  ring

theorem cap_qualifying (g : RowVector d) (b : ℝ) (F : RowVector d → ℝ) (w : Fin k → RowVector d) (x : RowVector d)
    (β : Fin k → ℝ) (hβ : ∑ i,β i=1) (hf : ∑ i,β i*F (w i)≤b+⟪x,g⟫) :
    cap g (fun i ↦ F (w i)-(b+⟪w i,g⟫)) (x-∑ i,β i • w i) β=‖x-∑ i,β i • w i‖ := by
  have h := plane_identity g b F w x β hβ
  unfold cap
  rw [max_eq_left (show (∑ i,β i*(F (w i)-(b+⟪w i,g⟫)))-⟪x-∑ i,β i • w i,g⟫≤0 by linarith only [h,hf]),add_zero]

variable {ν : Measure (Packet d k)} [IsProbabilityMeasure ν] {g : RowVector d} {m : Fin k → ℝ}
theorem LawSpec.slope_integrable (S : LawSpec ν g m) : Integrable Prod.fst ν :=
  Integrable.of_bound measurable_fst.aestronglyMeasurable 1 S.slope_cap
theorem LawSpec.integrable (S : LawSpec ν g m) : Integrable (centered g m) ν := by
  let f (a : Packet d k) : Fin (d+k) → ℝ := Fin.append (fun i ↦ (a.1-g) i) (fun i ↦ m i-a.2 i)
  have h : Integrable f ν := Integrable.of_eval fun i ↦ Fin.addCases
    (fun j ↦ show Integrable (fun a ↦ f a (Fin.castAdd k j)) ν by
      simp only [f,Fin.append_left,PiLp.sub_apply]
      exact ((EuclideanSpace.proj (𝕜:=ℝ) j).integrable_comp S.slope_integrable).sub (integrable_const _))
    (fun j ↦ show Integrable (fun a ↦ f a (Fin.natAdd d j)) ν by
      simp only [f,Fin.append_right]
      exact (integrable_const _).sub (S.slack_integrable j)) i
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+k) ↦ ℝ)).symm.toContinuousLinearMap.integrable_comp h

theorem LawSpec.centered_mean (S : LawSpec ν g m) : ∫ a,centered g m a ∂ν=0 := by
  ext i
  change EuclideanSpace.proj (𝕜:=ℝ) i (∫ a,centered g m a ∂ν)=0
  rw [←(EuclideanSpace.proj (𝕜:=ℝ) i).integral_comp_comm S.integrable]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · change (∫ a,(centered g m a) (Fin.castAdd k j) ∂ν)=0
    simp only [centered,panelPack,WithLp.ofLp_toLp,Fin.append_left,PiLp.sub_apply]
    have hi := (EuclideanSpace.proj (𝕜:=ℝ) j).integrable_comp S.slope_integrable
    change Integrable (fun a : Packet d k ↦ a.1 j) ν at hi
    have h := (EuclideanSpace.proj (𝕜:=ℝ) j).integral_comp_comm S.slope_integrable
    rw [S.mean_slope] at h
    change (∫ a : Packet d k,a.1 j ∂ν)=g j at h
    rw [integral_sub hi (integrable_const _),h,integral_const];simp
  · change (∫ a,(centered g m a) (Fin.natAdd d j) ∂ν)=0
    simp only [centered,panelPack,WithLp.ofLp_toLp,Fin.append_right]
    rw [integral_sub (integrable_const _) (S.slack_integrable j),S.mean_slack,integral_const];simp

omit [IsProbabilityMeasure ν] in
theorem LawSpec.projected_cap (S : LawSpec ν g m) (p : RowVector d) (β : Fin k → ℝ) (hβ : ∀ i,0≤β i) :
    projectionEssSup (ν.map (centered g m)) (panelPack p β)≤(cap g m p β : EReal) := by
  apply essSup_le_of_ae_le _
  apply (ae_map_iff (centered_measurable g m).aemeasurable (measurableSet_le (measurable_coe_real_ereal.comp
    (innerSL ℝ (panelPack p β)).continuous.measurable) measurable_const)).mpr
  filter_upwards [S.slope_cap,S.slack_pos] with a ha hs
  exact EReal.coe_le_coe_iff.mpr (fresh_cap g m p β hβ a ha hs)
end LastIterate.OraclePanel
