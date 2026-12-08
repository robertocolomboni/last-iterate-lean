module
public import LastIterate.Manuscript.NonnegativeRay
public import LastIterate.Lower.SharpMain
public import LastIterate.Lower.MinimaxUpper
import all LastIterate.Lower.WorstCase
import all LastIterate.Lower.SmallStep

/-! Revised Theorem sharp: the nonnegative class is a true subclass
of PUBLIC inputs, not knowledge of the hidden law. A learner may be
defined only on that class. Its extension on other problems is used
solely for the upper bound. The lower bound uses the actual two new
nonnegative half-line instances. -/
public section
namespace LastIterate.Nonnegative
open Set MeasureTheory WorstCase
open scoped RealInnerProductSpace

def nonnegativeLosses {d : ℕ} (p : PublicInput d) : Prop :=
  ∀ x z,0≤p.loss x z

abbrev Input (d : ℕ) := {p : PublicInput d // nonnegativeLosses p}
abbrev RestrictedInstance (d : ℕ) (D G : ℝ) :=
  {I : WorstCase.Instance d D G // nonnegativeLosses I.publicProblem.publicInput}

abbrev RestrictedInstance.input {d : ℕ} {D G : ℝ} (I : RestrictedInstance d D G) : Input d :=
  ⟨I.val.publicProblem.publicInput,I.property⟩

abbrev Learner (d n : ℕ) (_D _G _η : ℝ) := (p : Input d) → Procedure p.val n

variable {d n : ℕ} {D G η : ℝ}
variable {A : Learner d n D G η}

noncomputable def experiment (A : Learner d n D G η) (I : RestrictedInstance d D G) :
    Measure (Stream I.input.val (A I.input).seed n) :=
  (A I.input).seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.val.μ))

instance experiment_prob (A : Learner d n D G η) (I : RestrictedInstance d D G) :
    IsProbabilityMeasure (experiment (η:=η) A I) := by
  let m : Measure I.input.val.samples.carrier := I.val.μ
  let s := (A I.input).seed
  let _ : IsProbabilityMeasure m := I.val.probability
  let _ : IsProbabilityMeasure s.law := s.probability
  change IsProbabilityMeasure (s.law.prod (Measure.pi (fun _ : Fin n ↦ m)))
  infer_instance

noncomputable def excess (A : Learner d n D G η) (I : RestrictedInstance d D G)
    (ω : Stream I.input.val (A I.input).seed n) :=
  excessRisk I.val.publicProblem.H I.val.μ I.val.publicProblem.loss ((A I.input).path n ω)

noncomputable def mean (A : Learner d n D G η) (I : RestrictedInstance d D G) :=
  ∫ ω, excess (η:=η) A I ω ∂experiment (η:=η) A I

noncomputable def quant (A : Learner d n D G η) (δ : ℝ) (I : RestrictedInstance d D G) :=
  SmallStep.upperQuantile (experiment (η:=η) A I) (excess (η:=η) A I) δ

noncomputable def worstMean (A : Learner d n D G η) :=
  sSup (range (mean (D:=D) (G:=G) (η:=η) A))

noncomputable def worstQuant (A : Learner d n D G η) (δ : ℝ) :=
  sSup (range (quant (D:=D) (G:=G) (η:=η) A δ))

def Admissible (hn : 0<n) (A : Learner d n D G η) : Prop :=
  ∀ I : RestrictedInstance d D G,
    let p := I.val.publicProblem
    let a := A I.input
    let P := experiment (η:=η) A I
    (∀ᵐ ω ∂P,a.path 0 ω=p.start) ∧
    ∀ᵐ ω ∂P,HasSteps p.H (fun i ↦ (a.path i ω:Ambient d))
      (fun i v ↦ p.loss v (observation p.publicInput a.seed hn i ω)) η G n

noncomputable def complete (A : Learner d n D G η) (hn : 0<n) (hη : 0<η) (hG : 0≤G) :
    WorstCase.Learner d n D G η := by
  classical
  exact fun p ↦ if hp : nonnegativeLosses p then A ⟨p,hp⟩
    else PublicProx.learner (D:=D) MinimaxUpper.unitSeed hn hη hG p

theorem complete_on (A : Learner d n D G η) (hn : 0<n) (hη : 0<η) (hG : 0≤G) (p : Input d) :
    complete (D:=D) (G:=G) (η:=η) A hn hη hG p.val=A p := by
  classical
  simp [complete,p.property]

theorem complete_admissible (hn : 0<n) (hη : 0<η) (hG : 0≤G) (hA : Admissible (η:=η) hn A) :
    WorstCase.Admissible (D:=D) (G:=G) (η:=η) hn (complete A hn hη hG) := by
  classical
  intro I
  let p := I.publicProblem
  let P (a : Procedure p.publicInput n) : Prop :=
    (∀ᵐ ω ∂a.seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.μ)), a.path 0 ω=p.start) ∧
    ∀ᵐ ω ∂a.seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.μ)),
      HasSteps p.H (fun i ↦ (a.path i ω:Ambient d))
        (fun i v ↦ p.loss v (observation p.publicInput a.seed hn i ω)) η G n
  change P (complete A hn hη hG p.publicInput)
  by_cases h : nonnegativeLosses I.publicProblem.publicInput
  · let J : RestrictedInstance d D G := ⟨I,h⟩
    change P (complete A hn hη hG J.input.val)
    rw [complete_on A hn hη hG J.input]
    exact hA J
  · have hu := PublicProx.learner_admissible (d:=d) (D:=D) MinimaxUpper.unitSeed hn hη hG I
    rw [complete,dite_eq_right h]
    exact hu

theorem mean_complete (A : Learner d n D G η) (hn : 0<n) (hη : 0<η) (hG : 0≤G)
    (I : RestrictedInstance d D G) :
    WorstCase.mean (D:=D) (G:=G) (η:=η) (complete A hn hη hG) I.val=mean (η:=η) A I := by
  classical
  let f (a : Procedure I.input.val n) : ℝ :=
    ∫ ω, excessRisk I.val.publicProblem.H I.val.μ I.val.publicProblem.loss (a.path n ω)
      ∂a.seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.val.μ))
  change f (complete A hn hη hG I.input.val)=f (A I.input)
  exact congrArg f (complete_on A hn hη hG I.input)

theorem quant_complete (A : Learner d n D G η) (hn : 0<n) (hη : 0<η) (hG : 0≤G)
    (I : RestrictedInstance d D G) (δ : ℝ) :
    WorstCase.quant (D:=D) (G:=G) (η:=η) (complete A hn hη hG) δ I.val=quant (η:=η) A δ I := by
  classical
  let f (a : Procedure I.input.val n) : ℝ :=
    SmallStep.upperQuantile (a.seed.law.prod (Measure.pi (fun _ : Fin n ↦ I.val.μ)))
      (fun ω ↦ excessRisk I.val.publicProblem.H I.val.μ I.val.publicProblem.loss (a.path n ω)) δ
  change f (complete A hn hη hG I.input.val)=f (A I.input)
  exact congrArg f (complete_on A hn hη hG I.input)

noncomputable def slowWitness (e : Ambient d) (he : ‖e‖=1) (n : ℕ) (D G η : ℝ)
    (hD : 0≤D) (hG : 0≤G) (hη : 0≤η) : RestrictedInstance d D G := by
  refine ⟨slowInstance e he n D G η hD hG hη,?_⟩
  intro v z
  obtain ⟨x,hx,hv⟩ := v.2
  have hc : 0 ≤ ⟪e,(v:Ambient d)⟫ := by rw [←hv,SmallStep.coord_line he]; exact hx
  exact mul_nonneg (le_min hG (by positivity)) hc

noncomputable def clippedWitness (e : Ambient d) (he : ‖e‖=1) (n : ℕ) (D G η : ℝ)
    (hD : 0≤D) (hG : 0≤G) (hη : 0≤η) : RestrictedInstance d D G := by
  let B := SmallStep.clipPoint n η G
  refine ⟨lineInstance SmallStep.coin (SmallStep.clippedLoss G B) e he 0 le_rfl hD
    (SmallStep.clipped_learning_problem hG) (SmallStep.clipped_minimum hG (by dsimp [B,SmallStep.clipPoint];positivity)),?_⟩
  intro v z
  obtain ⟨x,hx,hv⟩ := v.2
  have hc : 0 ≤ ⟪e,(v:Ambient d)⟫ := by rw [←hv,SmallStep.coord_line he]; exact hx
  exact SmallStep.clipped_nonnegative hG hc z

/-- Fixed-step lower bounds for the actual class-restricted partial learner. -/
theorem lower {δ : ℝ} (hd : 0<d) (hn : 0<n) (hD : 0<D) (hG : 0<G) (hη : 0<η)
    (hδ : 0<δ) (hδ' : δ≤1/8) (A : Learner d n D G η) (hA : Admissible (η:=η) hn A) :
    meanRate n D G η/16≤worstMean (D:=D) (G:=G) (η:=η) A ∧
    quantRate n D G η δ/40≤worstQuant (D:=D) (G:=G) (η:=η) A δ := by
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hd
  let T := complete (D:=D) (G:=G) (η:=η) A hn hη hG.le
  have hT : WorstCase.Admissible (D:=D) (G:=G) (η:=η) hn T := complete_admissible hn hη hG.le hA
  let J₀ := slowWitness e he n D G η hD.le hG.le hη.le
  let J₁ := clippedWitness e he n D G η hD.le hG.le hη.le
  let I₀ := J₀.val
  let I₁ := J₁.val
  let z := observation I₁.publicProblem.publicInput (T I₁.publicProblem).seed hn
  let r₀ : SmallStep.EmbeddedRun (WorstCase.experiment (η:=η) T I₀) e
      (fun _ _ v ↦ SmallStep.slowSlope n D G η*v) D η G n := {
    W := fun t ω ↦ ((T I₀.publicProblem).path t ω:Ambient d)
    terminal_measurable := measurable_subtype_coe.comp (measurable_path hT I₀ le_rfl)
    initial := (hT I₀).1.mono (fun _ hh ↦ congrArg Subtype.val hh)
    feasible := ae_of_all _ (fun ω i _ ↦ ((T I₀.publicProblem).path i ω).2)
    steps := (hT I₀).2 }
  let r₁ : SmallStep.EmbeddedRun (WorstCase.experiment (η:=η) T I₁) e
      (fun i ω v ↦ SmallStep.clippedLoss G (SmallStep.clipPoint n η G) v (z i ω)) 0 η G n := {
    W := fun t ω ↦ ((T I₁.publicProblem).path t ω:Ambient d)
    terminal_measurable := measurable_subtype_coe.comp (measurable_path hT I₁ le_rfl)
    initial := (hT I₁).1.mono (fun _ hh ↦ congrArg Subtype.val hh)
    feasible := ae_of_all _ (fun ω i _ ↦ ((T I₁.publicProblem).path i ω).2)
    steps := (hT I₁).2 }
  have hs := finite_sample_run hT I₁
  have hb := SmallStep.sharp_clipped_embedded he hn hD hG hη hδ hδ' r₀ r₁
    (fun i hi ↦ hs.observed ⟨i,hi⟩) hs.iid_independent (fun i hi ↦ hs.law ⟨i,hi⟩)
  change meanRate n D G η/16≤max (WorstCase.mean (η:=η) T I₀) (WorstCase.mean (η:=η) T I₁) ∧
    quantRate n D G η δ/40≤max (WorstCase.quant (η:=η) T δ I₀) (WorstCase.quant (η:=η) T δ I₁) at hb
  rw [mean_complete A hn hη hG.le J₀,mean_complete A hn hη hG.le J₁,
    quant_complete A hn hη hG.le J₀,quant_complete A hn hη hG.le J₁] at hb
  have hM : BddAbove (range (mean (D:=D) (G:=G) (η:=η) A)) := by
    refine ⟨D*G+n*η*G^2,?_⟩
    rintro _ ⟨J,rfl⟩
    rw [←mean_complete A hn hη hG.le J]
    exact mean_cap hT hη.le hG.le J.val
  have hQ : BddAbove (range (quant (D:=D) (G:=G) (η:=η) A δ)) := by
    refine ⟨D*G+n*η*G^2,?_⟩
    rintro _ ⟨J,rfl⟩
    rw [←quant_complete A hn hη hG.le J δ]
    exact quant_cap hT hη.le hG.le hD.le hδ.le J.val
  exact ⟨SmallStep.worst_case_of_witnesses hM (mem_range_self J₀) (mem_range_self J₁) hb.1,
    SmallStep.worst_case_of_witnesses hQ (mem_range_self J₀) (mem_range_self J₁) hb.2⟩

def FixedSharp (d : ℕ) (a b : ℝ) : Prop :=
  ∀ {n : ℕ} {D G η : ℝ} (hn : 0<n) (_ : 0<D) (_ : 0<G) (_ : 0<η)
    (A : Learner d n D G η) (_ : Admissible (D:=D) (G:=G) (η:=η) hn A),
    (a*meanRate n D G η≤worstMean (D:=D) (G:=G) (η:=η) A ∧
      worstMean (D:=D) (G:=G) (η:=η) A≤b*meanRate n D G η) ∧
    ∀ δ : ℝ,0<δ → δ≤1/8 →
    a*quantRate n D G η δ≤worstQuant (D:=D) (G:=G) (η:=η) A δ ∧
      worstQuant (D:=D) (G:=G) (η:=η) A δ≤b*quantRate n D G η δ

theorem sharp_restricted {d : ℕ} (hd : 0<d) {K : ℝ} (hfull : WorstCase.FixedSharp d (1/40) K) :
    FixedSharp d (1/40) K := by
  intro n D G η hn hD hG hη A hA
  let T := complete (D:=D) (G:=G) (η:=η) A hn hη hG.le
  have hT : WorstCase.Admissible (D:=D) (G:=G) (η:=η) hn T := complete_admissible hn hη hG.le hA
  obtain ⟨⟨_,hm⟩,hq⟩ := hfull hn hD hG hη T hT
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hd
  let I₀ := slowWitness e he n D G η hD.le hG.le hη.le
  have hB := (bounded_performance hT hη.le hG.le hD.le (δ:=1/8) (by norm_num)).1
  have hlo := (lower hd hn hD hG hη (δ:=1/8) (by norm_num) le_rfl A hA).1
  have hrate : 0≤meanRate n D G η := by
    unfold meanRate
    exact add_nonneg (le_min (by positivity) (by positivity)) (by positivity)
  refine ⟨⟨by linarith only [hlo,hrate],?_⟩,?_⟩
  · unfold worstMean
    apply csSup_le (range_nonempty_iff_nonempty.mpr ⟨I₀⟩)
    rintro _ ⟨J,rfl⟩
    rw [←mean_complete A hn hη hG.le J]
    exact (le_csSup hB (mem_range_self J.val)).trans hm
  · intro δ hδ hδ'
    have hL := (lower hd hn hD hG hη hδ hδ' A hA).2
    have hBq := (bounded_performance hT hη.le hG.le hD.le hδ.le).2
    refine ⟨by linarith only [hL],?_⟩
    unfold worstQuant
    apply csSup_le (range_nonempty_iff_nonempty.mpr ⟨I₀⟩)
    rintro _ ⟨J,rfl⟩
    rw [←quant_complete A hn hη hG.le J δ]
    exact (le_csSup hBq (mem_range_self J.val)).trans ((hq δ hδ hδ').2)

/-- Both full and restricted statements: their lower bounds are derived
from two nonnegative witnesses. The upper estimates are supplied by the
unrestricted sharpness theorem. -/
theorem sharp_complete {d : ℕ} (hd : 0<d) :
    ∃ K : ℝ,0<K ∧ WorstCase.FixedSharp d (1/40) K ∧ FixedSharp d (1/40) K := by
  obtain ⟨K,hK,hfull⟩ := WorstCase.sharp hd
  have hr : FixedSharp d (1/40) K := sharp_restricted hd hfull
  refine ⟨K,hK,?_,hr⟩
  intro n D G η hn hD hG hη A hA
  let R : Learner d n D G η := fun p ↦ A p.val
  have hR : Admissible (η:=η) hn R := fun I ↦ hA I.val
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hd
  let J₀ := slowWitness e he n D G η hD.le hG.le hη.le
  have hm : worstMean (D:=D) (G:=G) (η:=η) R≤WorstCase.worstMean (η:=η) A := by
    unfold worstMean
    apply csSup_le (range_nonempty_iff_nonempty.mpr ⟨J₀⟩)
    rintro _ ⟨J,rfl⟩
    exact le_csSup ((bounded_performance hA hη.le hG.le hD.le (δ:=1/8) (by norm_num)).1)
      (mem_range_self J.val)
  obtain ⟨⟨hlo,_⟩,hq⟩ := hr hn hD hG hη R hR
  obtain ⟨⟨_,hup⟩,hupq⟩ := hfull hn hD hG hη A hA
  refine ⟨⟨hlo.trans hm,hup⟩,?_⟩
  intro δ hδ hδ'
  have hQ : worstQuant (D:=D) (G:=G) (η:=η) R δ≤WorstCase.worstQuant (η:=η) A δ := by
    unfold worstQuant
    apply csSup_le (range_nonempty_iff_nonempty.mpr ⟨J₀⟩)
    rintro _ ⟨J,rfl⟩
    exact le_csSup (bounded_performance hA hη.le hG.le hD.le hδ.le).2 (mem_range_self J.val)
  exact ⟨(hq δ hδ hδ').1.trans hQ,(hupq δ hδ hδ').2⟩

end LastIterate.Nonnegative

