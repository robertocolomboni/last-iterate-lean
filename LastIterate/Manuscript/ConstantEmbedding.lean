module
public import LastIterate.Manuscript.ConstantPolicy
import all LastIterate.Manuscript.ConstantPolicy
import all LastIterate.Manuscript.BoundedWitness
import all LastIterate.Manuscript.ConfidenceScalar
import all LastIterate.Manuscript.AverageConfidence
import all LastIterate.Lower.WorstCase
import all LastIterate.Schedules.Walk

/-! Embed the exact common affine experiment in every positive dimension.
The actual projection and proximal minimizers agree with the clipped scalar
recursion, and the rule is adapted and law-blind. -/
public section
namespace LastIterate.ConstantConfidence
open Set MeasureTheory ProbabilityTheory Real WorstCase ClassicalSteps ConfidenceScalar Schedules
open scoped RealInnerProductSpace
variable {d n : ℕ} {D G : ℝ}

abbrev segment₀ (e : Ambient d) (D : ℝ) : Set (Ambient d) :=
  (fun x : ℝ ↦ x•e) '' Icc 0 D

theorem segment₀_coord {e : Ambient d} (he : ‖e‖=1) {w : Ambient d} (hw : w∈segment₀ e D) :
    ⟪e,w⟫∈Icc 0 D := by
  obtain ⟨x,hx,rfl⟩ := hw
  simpa only [SmallStep.coord_line he] using hx

theorem segment₀_convex (e : Ambient d) (D : ℝ) : Convex ℝ (segment₀ e D) :=
  (convex_Icc 0 D).linear_image (LinearMap.toSpanSingleton ℝ (Ambient d) e)

theorem segment₀_zero (e : Ambient d) (hD : 0≤D) : (0:Ambient d)∈segment₀ e D :=
  ⟨0,⟨le_rfl,hD⟩,zero_smul ..⟩

noncomputable abbrev affineProblem (e : Ambient d) (D G : ℝ) (hD : 0≤D) : Problem d where
  samples := ⟨Obs,inferInstance⟩
  H := segment₀ e D
  loss w := loss G ⟪e,w⟫
  start := ⟨D•e,D,⟨hD,le_rfl⟩,rfl⟩

theorem affinePopulation (e : Ambient d) (he : ‖e‖=1) (hD : 0≤D) (hG : 0≤G)
    (μ : Measure Obs) [IsProbabilityMeasure μ] :
    PopulationLossOn (segment₀ e D) μ (fun w ↦ loss G ⟪e,w⟫) G := by
  let q := affine_data (convex_Icc (0:ℝ) D) ⟨le_rfl,hD⟩ μ hG
  refine ⟨?_,?_,?_,?_⟩
  · let c : segment₀ e D→Icc (0:ℝ) D := fun w ↦ ⟨⟪e,(w:Ambient d)⟫,segment₀_coord he w.2⟩
    have hc : Continuous (fun w : segment₀ e D ↦ ⟪e,(w:Ambient d)⟫) :=
      continuous_const.inner continuous_subtype_val
    have hm : Measurable c := hc.measurable.subtype_mk
    exact q.joint_measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  · intro z
    refine ⟨segment₀_convex e D,?_⟩
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ a b ha hb hab
    simpa only [inner_add_right,real_inner_smul_right,SmallStep.coord_line he,smul_eq_mul]
      using (q.sample_convex z).2 hv hw ha hb hab
  · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ z
    simpa only [SmallStep.coord_line he,←sub_smul,norm_smul,he,mul_one]
      using q.sample_lipschitz _ hv _ hw z
  · obtain ⟨v,hv,hi⟩ := q.anchor
    exact ⟨v•e,⟨v,hv,rfl⟩,by simpa only [SmallStep.coord_line he] using hi⟩

theorem affineMinimum (e : Ambient d) (he : ‖e‖=1) (μ : Measure Obs)
    (hmin : IsMinOn (populationRisk μ (loss G)) (Icc 0 D) 0) :
    IsMinOn (populationRisk μ (fun w ↦ loss G ⟪e,w⟫)) (segment₀ e D) 0 := by
  apply isMinOn_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  simpa only [populationRisk,inner_zero_right,SmallStep.coord_line he]
    using isMinOn_iff.mp hmin x hx

noncomputable abbrev affineInstance₀ (e : Ambient d) (he : ‖e‖=1) (hD : 0≤D) (hG : 0≤G)
    (μ : Measure Obs) [IsProbabilityMeasure μ]
    (hmin : IsMinOn (populationRisk μ (loss G)) (Icc 0 D) 0) : Instance d D G := by
  have hmin' := affineMinimum e he μ hmin
  have hzero := segment₀_zero e hD
  refine ⟨affineProblem e D G hD,μ,inferInstanceAs (IsProbabilityMeasure μ),
    affinePopulation e he hD hG μ,(SmallStep.line_isometry he).isClosedEmbedding.isClosedMap _ isClosed_Icc,
    segment₀_convex e D,⟨0,hzero,hmin'⟩,?_⟩
  have hm : (0:Ambient d)∈riskMinimizers (segment₀ e D) μ (fun w ↦ loss G ⟪e,w⟫) :=
    ⟨hzero,(optimalRisk_eq_of_min hzero hmin').symm⟩
  apply (Metric.infDist_le_dist_of_mem hm).trans
  change dist (D•e) 0≤D
  simp [norm_smul,he,abs_of_nonneg hD]

theorem affineDiameter (e : Ambient d) (he : ‖e‖=1) (hD : 0≤D) (hG : 0≤G)
    (μ : Measure Obs) [IsProbabilityMeasure μ]
    (hmin : IsMinOn (populationRisk μ (loss G)) (Icc 0 D) 0) :
    diameterCondition (affineInstance₀ e he hD hG μ hmin) := by
  change ∀ x∈segment₀ e D,∀ y∈segment₀ e D,‖x-y‖≤2*D
  rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
  rw [←sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [hv.1,hv.2,hw.1,hw.2]

abbrev stepSeed (s : StepLaw) : Seed := ⟨⟨ℝ,inferInstance⟩,s.law,s.probability⟩

noncomputable def affinePath (e : Ambient d) (hD : 0≤D) (G : ℝ) (s : StepLaw)
    (i : ℕ) (ω : Stream (affineProblem e D G hD).publicInput (stepSeed s) n) :
    (affineProblem e D G hD).H :=
  ⟨boundedPath D G ω.1 (read ω.2) i•e,_,bounded_mem hD G ω.1 (read ω.2) i,rfl⟩

theorem affinePath_adapted (e : Ambient d) (hD : 0≤D) (G : ℝ) (s : StepLaw) :
    ∀ i≤n, Measurable[sampleHistory (seedInfo (affineProblem e D G hD).publicInput (stepSeed s) n).field
      (fun j : Fin n ↦ (affineProblem e D G hD).samples.field.comap
      (coord (affineProblem e D G hD).publicInput (stepSeed s) j)) i]
      (affinePath (n:=n) e hD G s i) := by
  let p := (affineProblem e D G hD).publicInput
  let S := stepSeed s
  let F := sampleHistory (seedInfo p S n).field (fun j : Fin n ↦ p.samples.field.comap (coord p S j))
  let w (i : ℕ) (ω : Stream p S n) := boundedPath D G ω.1 (read ω.2) i
  have hw : ∀ i≤n,Measurable[F i] (w i) := by
    intro i
    induction i with
    | zero => intro _;exact measurable_const
    | succ i ih =>
      intro hi
      have hmono : F i≤F (i+1) := by
        apply sup_le_sup_left
        apply iSup_mono
        intro j
        exact iSup_le fun h ↦ le_iSup_of_le (Nat.lt_succ_of_lt h) le_rfl
      have hstep : Measurable[F (i+1)] (Prod.fst : Stream p S n→ℝ) :=
        measurable_iff_comap_le.mpr le_sup_left
      let j : Fin n := ⟨i,by omega⟩
      have hz : Measurable[F (i+1)] (fun ω : Stream p S n ↦ read ω.2 i) := by
        have hEq : (fun ω : Stream p S n ↦ read ω.2 i)=coord p S j := by
          funext ω
          exact read_in_range ω.2 j
        rw [hEq]
        exact measurable_iff_comap_le.mpr (le_sup_of_le_right
          (le_iSup_of_le j (le_iSup_of_le (Nat.lt_succ_self i) le_rfl)))
      change Measurable[F (i+1)] (fun ω : Stream p S n ↦
        min (max (w i ω-ω.1*(G*(read ω.2 i:ℝ))) 0) D)
      exact ((((ih (by omega)).mono hmono le_rfl).sub (hstep.mul
        (measurable_const.mul (measurable_subtype_coe.comp hz)))).max measurable_const).min measurable_const
  intro i hi
  exact ((hw i hi).smul_const e).subtype_mk

noncomputable abbrev affineRun (e : Ambient d) (hD : 0≤D) (G : ℝ) (s : StepLaw) :
    RandomRun (affineProblem e D G hD).publicInput n :=
  ⟨⟨stepSeed s,affinePath e hD G s,affinePath_adapted e hD G s⟩,id,measurable_id⟩

theorem affineRun_law (e : Ambient d) (hD : 0≤D) (G : ℝ) (s : StepLaw) :
    (affineRun (n:=n) e hD G s).hasLaw s := by
  change s.law.map id=s.law
  exact Measure.map_id

theorem affineRun_actual (e : Ambient d) (he : ‖e‖=1) (hD : 0≤D) (hG : 0≤G)
    (μ : Measure Obs) [IsProbabilityMeasure μ]
    (hmin : IsMinOn (populationRisk μ (loss G)) (Icc 0 D) 0)
    (s : StepLaw) (hn : 0<n) (b : Bool) :
    (affineRun (n:=n) e hD G s).actual (affineInstance₀ e he hD hG μ hmin) b hn := by
  let I := affineInstance₀ e he hD hG μ hmin
  let R := affineRun (n:=n) e hD G s
  refine ⟨ae_of_all _ (fun _ ↦ rfl),?_⟩
  have hpos : ∀ᵐ ω ∂R.measure I,0<ω.1 :=
    measurePreserving_fst.quasiMeasurePreserving.ae s.positive
  filter_upwards [hpos] with ω hη
  intro i hi
  let x := boundedPath D G ω.1 (read ω.2) i
  let z := read ω.2 i
  let v := G*(z:ℝ)
  let y := clip D (x-ω.1*v)
  let f : Ambient d→ℝ := fun w ↦ loss G ⟪e,w⟫ z
  have hobs : observation I.publicProblem.publicInput R.a.seed hn i ω=z := by
    change observation (affineProblem e D G hD).publicInput (stepSeed s) hn i ω=read ω.2 i
    rw [observation_fin _ _ _ (⟨i,hi⟩:Fin n)]
    exact (read_in_range ω.2 ⟨i,hi⟩).symm
  dsimp only
  rw [hobs]
  change if b then ExactAt (segment₀ e D) f (x•e) (y•e) ω.1
    else ProjectedAt (segment₀ e D) f (x•e) (y•e) ω.1 G
  have hf (u : Ambient d) : f u = plane f (x•e) (v•e) u := by
    dsimp [f,plane,v,loss]
    rw [SmallStep.coord_line he,real_inner_smul_left,inner_sub_right,SmallStep.coord_line he]
    ring
  have hproj : IsMinOn (fun u : Ambient d ↦ ‖u-(x•e-ω.1•(v•e))‖^2) (segment₀ e D) (y•e) := by
    apply isMinOn_iff.mpr
    rintro _ ⟨u,hu,rfl⟩
    rw [smul_smul,←sub_smul,←sub_smul,←sub_smul,norm_smul,norm_smul,he,mul_one,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
    have hv := clip_variational hD (x-ω.1*v) hu
    change (x-ω.1*v-y)*(u-y)≤0 at hv
    nlinarith only [hv,sq_nonneg (u-y)]
  cases b with
  | true =>
    simp only [↓reduceIte]
    have hh := (projected_iff (f:=f) hη).mp hproj
    simpa only [←hf] using hh
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    refine ⟨v•e,?_,?_,hproj⟩
    · rw [norm_smul,he,mul_one,Real.norm_eq_abs]
      dsimp [v]
      rw [abs_mul,abs_of_nonneg hG]
      exact mul_le_of_le_one_right hG (abs_le.mpr z.2)
    · intro u _
      exact (hf u).ge

theorem affineRun_gap (e : Ambient d) (he : ‖e‖=1) (hD : 0≤D) (hG : 0≤G)
    (μ : Measure Obs) [IsProbabilityMeasure μ]
    (hmin : IsMinOn (populationRisk μ (loss G)) (Icc 0 D) 0)
    (s : StepLaw) (ω : ℝ×Sample n) :
    (affineRun (n:=n) e hD G s).gap (affineInstance₀ e he hD hG μ hmin) ω=boundedGap D G μ ω := by
  let w := boundedPath D G ω.1 (read ω.2) n
  change excessRisk (segment₀ e D) μ (fun x ↦ loss G ⟪e,x⟫) (w•e)=
    excessRisk (Icc 0 D) μ (loss G) w
  rw [excessRisk,excessRisk,optimalRisk_eq_of_min (segment₀_zero e hD) (affineMinimum e he μ hmin),
    optimalRisk_eq_of_min (show (0:ℝ)∈Icc 0 D from ⟨le_rfl,hD⟩) hmin]
  simp only [populationRisk,SmallStep.coord_line he,inner_zero_right]

/-- Refute any smaller uniform factor, with the genuine bounded instance
and with the particular admissible affine supporting vectors of the paper. -/
theorem policy_lower_at_k (hd : 0<d) (hD : 0<D) (hG : 0<G) {k : ℕ}
    (hn : 0<n) (hk : 1≤k) (hkn : k≤n)
    (hsize : ((k:ℝ)^(1/4:ℝ))^3≤sqrt n)
    {J : Set ℝ} (hJ₀ : (1/16:ℝ)∈J) (hJ₁ : (1/4:ℝ)^k/4∈J)
    (b : Bool) (policy : Policy d) {K : ℝ} (hU : Uniform d n D G b hn J policy K) :
    (1/64:ℝ)*(k:ℝ)^(1/4:ℝ)≤K := by
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hd
  let p := affineProblem e D G hD.le
  let s := policy p.publicInput
  obtain ⟨μ,hμ,hmin,δ,hδ,hlow⟩ := bounded_lower_at_k hk hkn hsize hD hG s.law s.positive
  let I := affineInstance₀ e he hD.le hG.le μ hmin
  let R := affineRun (n:=n) e hD.le G s
  have hδJ : δ∈J := hδ.elim (fun h ↦ h.symm ▸ hJ₀) (fun h ↦ h.symm ▸ hJ₁)
  have hg := hU I (affineDiameter e he hD.le hG.le μ hmin) R
    (affineRun_law e hD.le G s) (affineRun_actual e he hD.le hG.le μ hmin s hn b) δ hδJ
  change 1-δ≤(s.law.prod (iid μ n)).real {w | R.gap I w≤K*confidenceRate n D G δ} at hg
  have hge : {w : ℝ×Sample n | R.gap I w≤K*confidenceRate n D G δ}=
      {w : ℝ×Sample n | boundedGap D G μ w≤K*confidenceRate n D G δ} := by
    ext w
    exact Iff.of_eq (congrArg (fun x : ℝ ↦ x≤K*confidenceRate n D G δ)
      (affineRun_gap e he hD.le hG.le μ hmin s w))
  rw [hge] at hg
  by_contra! hbad
  have hrate : 0≤confidenceRate n D G δ := by unfold confidenceRate;positivity
  have hsub : {w : ℝ×Sample n | (1/64:ℝ)*(k:ℝ)^(1/4:ℝ)*confidenceRate n D G δ<boundedGap D G μ w}⊆
      {w | boundedGap D G μ w≤K*confidenceRate n D G δ}ᶜ := by
    intro w hw hc
    exact (not_lt_of_ge (hc.trans (mul_le_mul_of_nonneg_right hbad.le hrate))) hw
  have hm := measureReal_mono (μ:=s.law.prod (iid μ n)) hsub
  have hmeas : Measurable (boundedGap (n:=n) D G μ) := by
    have hdata := affine_data (convex_Icc (0:ℝ) D) ⟨le_rfl,hD.le⟩ μ hG.le
    let W : ℝ×Sample n→Icc (0:ℝ) D := fun w ↦
      ⟨boundedPath D G w.1 (read w.2) n,bounded_mem hD.le G w.1 (read w.2) n⟩
    have hW : Measurable W := (bounded_path_measurable (n:=n) D G n).subtype_mk
    exact ((hdata.lipschitzOnWith hG.le).continuousOn.domRestrict.measurable.comp hW).sub measurable_const
  rw [probReal_compl_eq_one_sub (measurableSet_le hmeas measurable_const)] at hm
  linarith only [hm,hg,hlow]

end LastIterate.ConstantConfidence
