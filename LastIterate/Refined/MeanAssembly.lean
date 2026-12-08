module
public import LastIterate.Refined.Configured
public import LastIterate.Localization.MeanTransfer
public import LastIterate.Panel.LocalMain

/-! Pass from a proved one-level stochastic recursion to the normalized
mean, selecting all numerical constants before the data, dimension,
horizon or integration level. -/
@[expose] public section
namespace LastIterate.Refined
open Set Real MeasureTheory Refinement Cross Panel Signs Normalization LastIterate.Localization
universe u v
def ConfiguredSupplier : Prop :=
  ∀ {Q : ℕ} {c Cp C γ U R B α b M : ℝ},
  FixedPanelUniform.{u,v} 4380000 c Cp γ Q → 0<Q → 0<c → 0<Cp → Cp≤C → 0<γ → γ≤1 →
  SamplingRoom Q c C U R B → 0≤B → 0<α → α≤1/8 → 0<b → stochasticRoom B α≤M →
  ConfiguredRate.{u,v} Q c Cp C γ U R B α b M

theorem normalized_mean_of_config (hs : ConfiguredSupplier.{u,v}) :
    ∃ K : ℝ,0<K ∧ NormalizedMeanRate.{u,v} dimPenalty K := by
  obtain ⟨c,Cp,γ,Q,hc,hCp,hγ,hγ',hQ,_,hp,_⟩ := panel_local.{u,v} 4380000 (by norm_num)
  let C := max 1 Cp
  have hQ' : 0<Q := by omega
  obtain ⟨U,R,B,α,b,hr,hα,hα',hb,_,hlevel⟩ := refined_calibration (C:=C) hQ' hc (le_max_left ..) hγ
  have hB : 0≤B := by
    have hh := (hr.room 1 (by decide)).2.2.2.1
    simpa only [Nat.cast_one,mul_one] using (Nat.cast_nonneg _).trans hh
  let M := stochasticRoom B α
  have hM : 1≤M := le_max_left ..
  obtain ⟨T,_,hT⟩ := hlevel M hM
  have hcfg : ConfiguredRate.{u,v} Q c Cp C γ U R B α b M :=
    hs hp hQ' hc hCp (le_max_right ..) hγ hγ' hr hB hα hα' hb (le_refl M)
  obtain ⟨K,hK,hmean⟩ := integrated_tail.{v} (T:=T) (B:=10^18*(1+B)) (by positivity) hb hr.moment
  refine ⟨K,hK,?_⟩
  intro Ω Z _ _ d n H μ _ loss P _ η seed W samples x₀ run p hη hH hclosed hdiam hd hn
  have bounded : Bornology.IsBounded H := Metric.isBounded_iff.mpr ⟨2,fun x hx y hy ↦ by
    simpa only [dist_eq_norm] using hdiam x hx y hy⟩
  have comp := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed,bounded⟩
  have attained := comp.exists_isMinOn ⟨x₀,x₀.2⟩ (p.lipschitzOnWith (by norm_num)).continuousOn
  exact hmean (terminal_excess_integrable run p hdiam)
    (.of_forall fun w ↦ div_nonneg (excessRisk_nonneg (W n w).2 attained) hη.le) hd (by positivity)
    (fun L hL ↦ hcfg run p hη hH hclosed hdiam hd hn L (hT hd _ _ hL))

end LastIterate.Refined
