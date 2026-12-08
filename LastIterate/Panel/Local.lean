module

public import LastIterate.Panel.LocalAssembly

/-! # The conditional local panel at a prescribed start and fixed lengths -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped BigOperators RealInnerProductSpace
universe u v

/-- One numerical choice, valid for *all* experiments, feasible sets,
lists, admissible starts, and row laws. Both the literal conditional
moment formulation and the masked motion-tail formulation are included.
The lengths in this statement are prescribed deterministic integers. -/
@[expose] def FixedPanelUniform (C₀ c C γ : ℝ) (Q : ℕ) : Prop :=
  ∀ {Ω : Type v} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {d r k n : ℕ} {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
    (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (_ : 0<η) (_ : Convex ℝ H) (_ : IsClosed H) (_ : Bornology.IsBounded H)
    {s J t : ℕ} (_ : 0<J) (_ : s+J≤n) (_ : 0<t) (_ : ∀ b:Fin r,2*(t*Q^b.val)≤J)
    (_ : C*((d:ℝ)+k+2) ≤ r) {u v : ℝ} (_ : 2≤u)
    (a : Ω → Fin r → ℕ) (_ : Measurable a) (_ : P.map a = Cross.rowLaw Q r t)
    (_ : Indep (MeasurableSpace.comap a inferInstance) (seed.field ⊔ ⨆ i:Fin n,mZ.comap (z i.val)) P)
    (w : Fin k → Ω → H) (_ : ∀ i, Measurable[run.filtration (n-J)] (w i)),
    let hη : 0<η := ‹0<η›
    let V (l:ℕ) := forecastValue o hη W n l
    let good (I:Set Ω) := ∃ B : Set Ω,
      MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap a inferInstance] B ∧
        CondSmall P (run.filtration s) B (C*(r+1)*exp (-u)+C*exp (-c*r)) ∧
        ∀ᵐ ω ∂P, ω∈I → ω∉B → PanelVariation (fun l ↦ V l ω) n s J (fun b:Fin r ↦ 2*(t*Q^b.val)) v →
          LocalConclusions (populationRisk μ loss) η γ C v u (optimalRisk H μ loss+η*V s ω)
            (W n ω) (a ω) (fun i ↦ w i ω) (fun b ↦ W (n-a ω b) ω)
    (∀ I : Set Ω, MeasurableSet[run.filtration s] I →
      MotionOn P (run.filtration s) I o W n J η (exp 1*C₀) u → good I) ∧
      ((∀ j, 0<j → j≤J → ∀ p:ℝ,2≤p →
          P[fun ω ↦ (panelMotion o η W (n-j) j ω)^p | run.filtration s] ≤ᵐ[P]
            fun _ ↦ (C₀*η*sqrt (j*p))^p) → good Set.univ)

/-- Fixed-prescription version of panel:local. The guaranteed fraction
and integer ratio are from the *same* one-sided sign theorem; constants
are chosen before all dimensions, horizons, spaces and data laws. -/
theorem panel_local_fixed (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ c C γ : ℝ, ∃ Q : ℕ, 0<c ∧ 0<C ∧ 0<γ ∧ 8≤Q ∧
      (∃ cₛ Cₛ : ℝ, 0<cₛ ∧ 0<Cₛ ∧ OneSidedSignConclusions.{u} cₛ Cₛ γ Q) ∧
      FixedPanelUniform.{u,v} C₀ c C γ Q := by
  obtain ⟨cₛ,Cₛ,γ,Q,hcₛ,hCₛ,hγ,hQ,hs⟩ := sign_theorem_complete.{u}
  let K := exp 1*C₀
  let c := min cₛ (3*γ/4)
  let C := max 8 (max Cₛ (max (32*floorConstant K) (floorConstant K+20*K+K^2+1)))
  have hK : 0<K := mul_pos (exp_pos _) hC₀
  have hC : 8≤C := le_max_left .. 
  have hCs : Cₛ≤C := (le_max_left ..).trans (le_max_right ..)
  have hC₁ : 32*floorConstant K ≤ C := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hC₂ : floorConstant K+20*K+K^2+1 ≤ C := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  refine ⟨c,C,γ,Q,lt_min hcₛ (by positivity),by linarith,hγ,hQ,⟨cₛ,Cₛ,hcₛ,hCₛ,hs⟩,?_⟩
  intro Ω Z mΩ mZ P hP μ hμ d r k n H loss η seed W z x₀ run p o hη hH hc hD s J t hJ hstart ht hT hr u v hu a ha hl hind w hw hη' V good
  have hdim : Cₛ*((d:ℝ)+k+1) ≤ r := (mul_le_mul_of_nonneg_right hCs (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (by linarith : (d:ℝ)+k+1 ≤ d+k+2) (by linarith)).trans hr)
  have hbudget :
      (((exp (-u)+r*(2*exp (-u)))+r*(6*exp (-u)))+exp (-(3/4:ℝ)*γ*r)+exp (-cₛ*r)) ≤
        C*(r+1)*exp (-u)+C*exp (-c*r) := by
    have h₁ : exp (-(3/4:ℝ)*γ*r) ≤ exp (-c*r) := exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right (min_le_right cₛ (3*γ/4)) (Nat.cast_nonneg r)
      dsimp [c]; linarith only [hh])
    have h₂ : exp (-cₛ*r) ≤ exp (-c*r) := exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right (min_le_left cₛ (3*γ/4)) (Nat.cast_nonneg r)
      dsimp [c]; linarith only [hh])
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hC (show 0≤((r:ℝ)+1)*exp (-u) by positivity),
      mul_le_mul_of_nonneg_right hC (exp_pos (-c*r)).le,(exp_pos (-u)).le,(exp_pos (-c*r)).le]
  have hmask (I : Set Ω) (hI : MeasurableSet[run.filtration s] I)
      (hm : MotionOn P (run.filtration s) I o W n J η K u) : good I := by
    by_cases hv : 0≤v
    · obtain ⟨B,hB,hbound,hend⟩ := local_assemble run p o hη hH hc hD hJ hstart ht (by omega : 0<Q) hT
        hK hu hv hγ hC₁ hC₂ hs hdim I hI hm a ha hl hind w hw
      exact ⟨B,hB,hbound.trans (.of_forall fun _ ↦ hbudget),hend⟩
    · refine ⟨∅,@MeasurableSet.empty _ (run.filtration n ⊔ MeasurableSpace.comap a inferInstance),?_,.of_forall fun ω _ _ hv' ↦ (hv ((abs_nonneg _).trans hv'.1)).elim⟩
      simp only [CondSmall,Set.indicator_empty',condExp_zero,Filter.EventuallyLE]
      exact .of_forall fun _ ↦ by change 0≤_; positivity
  refine ⟨hmask,fun hm ↦ hmask Set.univ .univ ?_⟩
  intro j hj hjJ
  have hh := panel_motion_exception run p o hη hj (by omega : n-j+j≤n) hC₀ (by linarith : 0<u) (hm j hj hjJ u hu)
  simpa only [Set.univ_inter] using hh

end LastIterate.Panel
