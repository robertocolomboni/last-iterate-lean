module

public import LastIterate.Lower.AffineMinimax
import all LastIterate.Lower.AffineTesting
import all LastIterate.Lower.AffineMinimax
import all LastIterate.Lower.SmallStep
import Mathlib.Tactic.Positivity

/-! Actual bounded-feature/label sample space and hinge loss of 1132–1153.
The Bernoulli signs are latent: the learner receives actual (feature,label)
pairs, with their pushforward iid law and a fixed independent seed.
The two geometric witnesses are defined in HingeEmbeddings. -/

public section
namespace LastIterate.HingeExperiment
open WorstCase AffineTesting AffineMinimax Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace

abbrev Datum (d : ℕ) (G : ℝ) := (closedBall (0 : Ambient d) G) × Bool
def sign (b : Bool) : ℝ := if b then 1 else -1
noncomputable def hinge {d : ℕ} {G : ℝ} (w : Ambient d) (z : Datum d G) :=
  max (1-sign z.2*⟪w,(z.1 : Ambient d)⟫) 0

variable {d n : ℕ} {D G δ : ℝ}

theorem hinge_measurable : Measurable (fun q : Ambient d × Datum d G ↦ hinge q.1 q.2) := by
  apply Measurable.max _ measurable_const
  apply measurable_const.sub
  have hi : Continuous (fun v : Ambient d × Ambient d ↦ ⟪v.1,v.2⟫) := continuous_fst.inner continuous_snd
  exact ((measurable_of_finite sign).comp (measurable_snd.comp measurable_snd)).mul
    (hi.measurable.comp (measurable_fst.prodMk (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))))

theorem hinge_convex {H : Set (Ambient d)} (hc : Convex ℝ H) (z : Datum d G) :
    ConvexOn ℝ H (fun w ↦ hinge w z) := by
  apply ConvexOn.sup _ (convexOn_const 0 hc)
  refine ⟨hc,?_⟩
  intro x _ y _ a b _ _ hab
  simp only [inner_add_left,real_inner_smul_left,smul_eq_mul]
  exact le_of_eq (by linear_combination -hab)

theorem hinge_lipschitz (x y : Ambient d) (z : Datum d G) :
    |hinge x z-hinge y z| ≤ G*‖x-y‖ := by
  have hZ : ‖(z.1 : Ambient d)‖ ≤ G := by simpa only [mem_closedBall,dist_zero_right] using z.1.2
  apply (abs_max_sub_max_le_abs ..).trans
  have he : (1-sign z.2*⟪x,(z.1 : Ambient d)⟫)-(1-sign z.2*⟪y,(z.1 : Ambient d)⟫) =
      -(sign z.2*⟪x-y,(z.1 : Ambient d)⟫) := by rw [inner_sub_left]; ring
  rw [he,abs_neg,abs_mul,show |sign z.2|=1 by cases z.2 <;> norm_num [sign],one_mul,mul_comm G]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left hZ (norm_nonneg _))

noncomputable abbrev line (o e : Ambient d) (x : ℝ) := o + x • e

structure Witness (d : ℕ) (D G : ℝ) where
  o : Ambient d
  e : Ambient d
  unit : ‖e‖=1
  B : ℝ
  Bpos : 0<B
  within : B≤D
  k : ℝ
  kpos : 0<k
  offset : ℝ
  encode : Bool → Datum d G
  decode : Datum d G → Bool
  measurable_decode : Measurable decode
  recover : Function.LeftInverse decode encode
  on_support : ∀ x ∈ Icc (-B) B, ∀ b, hinge (line o e x) (encode b) = offset-sign b*k*x

namespace Witness
variable (g : Witness d D G)

noncomputable abbrev dom := (line g.o g.e) '' Icc (-g.B) g.B
noncomputable abbrev c (w : Ambient d) := ⟪g.e,w-g.o⟫
theorem c_line (x : ℝ) : g.c (line g.o g.e x) = x := by simp [c,line,SmallStep.coord_line g.unit]
theorem c_mem {w : Ambient d} (hw : w ∈ g.dom) : g.c w ∈ Icc (-g.B) g.B := by
  obtain ⟨x,hx,rfl⟩ := hw; simpa only [c_line] using hx
theorem coe_line {w : Ambient d} (hw : w ∈ g.dom) : line g.o g.e (g.c w) = w := by
  obtain ⟨x,_,rfl⟩ := hw; rw [c_line]
theorem c_meas : Measurable g.c := (continuous_const.inner (continuous_id.sub continuous_const)).measurable

theorem convex : Convex ℝ g.dom := by
  simpa only [AffineMinimax.segment,image_image,Function.comp_def] using (seg_convex g.e g.B).translate g.o

theorem closed : IsClosed g.dom := by
  have hiso : Isometry (line g.o g.e) := Isometry.of_dist_eq (fun x y ↦ by
    simp only [line,dist_add_left]; exact (SmallStep.line_isometry g.unit).dist_eq _ _)
  exact hiso.isClosedEmbedding.isClosedMap _ isClosed_Icc

theorem start : g.o ∈ g.dom := ⟨0,⟨by linarith [g.Bpos],g.Bpos.le⟩,by simp [line]⟩

noncomputable abbrev problem : Problem d where
  samples := ⟨Datum d G,inferInstance⟩
  H := g.dom
  loss := hinge
  start := ⟨g.o,g.start⟩

noncomputable abbrev μ (r : Bias) := (law r).map g.encode
theorem preserving (r : Bias) : MeasurePreserving g.encode (law r) (g.μ r) := ⟨measurable_of_finite _,rfl⟩
instance (r : Bias) : IsProbabilityMeasure (g.μ r) := (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr inferInstance

theorem data (r : Bias) : PopulationLossOn g.dom (g.μ r) hinge G := by
  have hm (w : Ambient d) : Measurable (hinge (G:=G) w) :=
    hinge_measurable.comp (measurable_const.prodMk measurable_id)
  refine ⟨hinge_measurable.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd),
    hinge_convex g.convex,fun x _ y _ z ↦ hinge_lipschitz x y z, g.o,g.start,?_⟩
  exact (integrable_map_measure (hm _).aestronglyMeasurable (measurable_of_finite _).aemeasurable).mpr Integrable.of_finite

theorem risk (r : Bias) {w : Ambient d} (hw : w ∈ g.dom) :
    populationRisk (g.μ r) hinge w = g.offset-r.val*g.k*g.c w := by
  obtain ⟨x,hx,rfl⟩ := hw
  have hm : Measurable (hinge (G:=G) (line g.o g.e x)) :=
    hinge_measurable.comp (measurable_const.prodMk measurable_id)
  rw [g.c_line,populationRisk,integral_map (measurable_of_finite _).aemeasurable hm.aestronglyMeasurable]
  simp only [g.on_support x hx]
  rw [law,integral_add_measure]
  · simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal (weight_nonneg _ _)]
    simp [weight,sign]; ring
  all_goals apply Integrable.smul_measure <;> simp

noncomputable abbrev peak (s : Bool) := if s then g.B else -g.B
theorem peak_mem (s : Bool) : line g.o g.e (g.peak s) ∈ g.dom := by
  refine ⟨_,?_,rfl⟩
  cases s <;> simp [peak,g.Bpos.le]

theorem peak_min (r : Bias) (hr : 0≤r.val) (s : Bool) :
    IsMinOn (populationRisk (g.μ (sideBias r s)) hinge) g.dom (line g.o g.e (g.peak s)) := by
  apply isMinOn_iff.mpr
  intro w hw
  rw [g.risk _ (g.peak_mem s),g.risk _ hw,g.c_line]
  obtain ⟨hlo,hhi⟩ := g.c_mem hw
  cases s <;> simp [peak,sideBias,AffineTesting.flip]
  · nlinarith only [mul_nonneg (mul_nonneg hr g.kpos.le) (show 0 ≤ g.B+g.c w by linarith)]
  · nlinarith only [mul_nonneg (mul_nonneg hr g.kpos.le) (sub_nonneg.mpr hhi)]

theorem peaks_exact (r : Bias) (hr : 0<r.val) (s : Bool) :
    riskMinimizers g.dom (g.μ (sideBias r s)) hinge = {line g.o g.e (g.peak s)} ∧
      dist g.o (line g.o g.e (g.peak s)) = g.B := by
  have hp := g.peak_min r hr.le s
  have hm := g.peak_mem s
  constructor
  · ext w
    constructor
    · rintro ⟨hw,ho⟩
      change populationRisk _ _ w = optimalRisk _ _ _ at ho
      rw [optimalRisk_eq_of_min hm hp,g.risk _ hw,g.risk _ hm,g.c_line] at ho
      have hz : (sideBias r s).val*g.k ≠ 0 := mul_ne_zero (by cases s <;> simp [sideBias,AffineTesting.flip,hr.ne']) g.kpos.ne'
      have he := mul_left_cancel₀ hz (sub_right_inj.mp ho)
      rw [← g.coe_line hw,he]; exact mem_singleton _
    · rintro (rfl : w = _); exact ⟨hm,(optimalRisk_eq_of_min hm hp).symm⟩
  · cases s <;> simp [line,peak,dist_eq_norm,norm_smul,g.unit,abs_of_nonneg g.Bpos.le]

noncomputable abbrev instanceOf (r : Bias) (hr : 0<r.val) (s : Bool) : Instance d D G := by
  refine ⟨g.problem,g.μ (sideBias r s),inferInstanceAs (IsProbabilityMeasure (g.μ _)),g.data _,g.closed,g.convex,
    ⟨_,g.peak_mem s,g.peak_min r hr.le s⟩,?_⟩
  change infDist g.o (riskMinimizers g.dom (g.μ (sideBias r s)) hinge) ≤ D
  rw [(g.peaks_exact r hr s).1,infDist_singleton,(g.peaks_exact r hr s).2]
  exact g.within

theorem excess (r : Bias) (hr : 0<r.val) (s : Bool) {w : Ambient d} (hw : w ∈ g.dom) :
    excessRisk g.dom (g.μ (sideBias r s)) hinge w = (if s then g.B-g.c w else g.B+g.c w)*(r.val*g.k) := by
  rw [excessRisk,optimalRisk_eq_of_min (g.peak_mem s) (g.peak_min r hr.le s),g.risk _ hw,g.risk _ (g.peak_mem s),g.c_line]
  cases s <;> simp [peak,sideBias,AffineTesting.flip] <;> ring

noncomputable abbrev observe {U : Type*} (ω : U × (Fin n → Bool)) : U × (Fin n → Datum d G) :=
  (ω.1,fun i ↦ g.encode (ω.2 i))

theorem seeded_map {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν] (r : Bias) (n : ℕ) :
    MeasurePreserving (g.observe (U:=U) (n:=n)) (ν.prod (sample r n))
       (ν.prod (Measure.pi fun _ : Fin n ↦ g.μ r)) :=
  (MeasurePreserving.id ν).prod (measurePreserving_pi _ _ (fun _ ↦ g.preserving r))

noncomputable abbrev experiment (a : FullProcedure g.problem.publicInput n) (r : Bias) :=
  a.seed.law.prod (Measure.pi fun _ : Fin n ↦ g.μ r)
noncomputable abbrev gap (a : FullProcedure g.problem.publicInput n) (r : Bias)
    (ω : Stream g.problem.publicInput a.seed n) := excessRisk g.dom (g.μ r) hinge (a.output ω).val

theorem hard (a : FullProcedure g.problem.publicInput n) (hn : 0<n) (hδ : 0<δ) (hd : δ≤1/8) :
    let r := chosen n δ
    let q := g.B*g.k*r.val
    ∃ s : Bool, let f := g.gap a (sideBias r s)
                let P := g.experiment a (sideBias r s)
                Measurable f ∧ (∀ ω, f ω ∈ Icc 0 (2*q)) ∧ δ < P.real {ω | q ≤ f ω} := by
  let r := chosen n δ
  have hr : 0<r.val := separation_pos hn hδ hd
  let X (ω : Stream g.problem.publicInput a.seed n) := g.c (a.output ω)
  have hX : Measurable X := g.c_meas.comp (measurable_subtype_coe.comp a.measurable)
  let E := {ω | X ω ≤ 0}
  have hE : MeasurableSet E := measurableSet_le hX measurable_const
  let Z := g.observe (U:=a.seed.space.carrier) (n:=n)
  have hZ (t : Bias) := g.seeded_map a.seed.law t n
  have herr := lt_of_lt_of_le (chosen_error_strict hn hδ hd)
    (seeded_testing a.seed.law r n (Z ⁻¹' E) (hE.preimage (hZ r).measurable))
  have hmap (t : Bias) (F : Set (Stream g.problem.publicInput a.seed n)) (hf : MeasurableSet F) :
      (a.seed.law.prod (sample t n)).real (Z ⁻¹' F) = (g.experiment a t).real F := by
    rw [measureReal_def,measureReal_def,← Measure.map_apply (hZ t).measurable hf,(hZ t).map_eq]
  let event (s : Bool) := if s then E else Eᶜ
  have hevent : ∃ s : Bool, δ < (g.experiment a (sideBias r s)).real (event s) := by
    rcases lt_max_iff.mp herr with h|h
    · exact ⟨true,h.trans_eq (hmap r E hE)⟩
    · exact ⟨false,h.trans_eq (hmap _ Eᶜ hE.compl)⟩
  obtain ⟨s,hs⟩ := hevent
  have hex (s : Bool) (ω) : g.gap a (sideBias r s) ω = (if s then g.B-X ω else g.B+X ω)*(r.val*g.k) :=
    g.excess r hr s (a.output ω).2
  refine ⟨s,?_,?_,?_⟩
  · change Measurable (g.gap a (sideBias r s))
    rw [funext (hex s)]
    cases s
    · exact (measurable_const.add hX).mul measurable_const
    · exact (measurable_const.sub hX).mul measurable_const
  · intro ω
    rw [hex s ω]
    obtain ⟨hlo,hhi⟩ := g.c_mem (a.output ω).2
    change -g.B ≤ X ω at hlo
    change X ω ≤ g.B at hhi
    have h₁ := mul_nonneg (mul_nonneg hr.le g.kpos.le) (show 0 ≤ g.B+X ω by linarith)
    have h₂ := mul_nonneg (mul_nonneg hr.le g.kpos.le) (sub_nonneg.mpr hhi)
    change _ ∈ Icc 0 (2*(g.B*g.k*r.val))
    cases s <;> simp only [Bool.false_eq_true,↓reduceIte,mem_Icc] <;> constructor <;> nlinarith only [h₁,h₂]
  · apply lt_of_lt_of_le hs (measureReal_mono ?_)
    intro ω hω
    change g.B*g.k*r.val ≤ _
    rw [hex s ω]
    cases s
    · have hX0 : 0 ≤ X ω := le_of_not_ge (show ¬ X ω ≤ 0 from hω)
      simp only [Bool.false_eq_true,↓reduceIte]
      nlinarith only [mul_nonneg (mul_nonneg hr.le g.kpos.le) hX0]
    · have hX0 : X ω ≤ 0 := hω
      simp only [↓reduceIte]
      nlinarith only [mul_nonneg (mul_nonneg hr.le g.kpos.le) (neg_nonneg.mpr hX0)]

/-- Actual expected excess and actual upper quantile under the SAME adverse
law for the given confidence. The two threshold events have not been
substituted for either quantity. -/
theorem performance (a : FullProcedure g.problem.publicInput n) (hn : 0<n) (hδ : 0<δ) (hd : δ≤1/8) :
    let r := chosen n δ
    let q := g.B*g.k*r.val
    ∃ s : Bool, let f := g.gap a (sideBias r s)
                let P := g.experiment a (sideBias r s)
                Integrable f P ∧ q*δ ≤ ∫ ω, f ω ∂P ∧ q ≤ SmallStep.upperQuantile P f δ := by
  obtain ⟨s,hm,hb,hp⟩ := g.hard a hn hδ hd
  let r := chosen n δ
  let f := g.gap a (sideBias r s)
  let P := g.experiment a (sideBias r s)
  let q := g.B*g.k*r.val
  have hq : 0≤q := mul_nonneg (mul_nonneg g.Bpos.le g.kpos.le) (separation_pos hn hδ hd).le
  have hi : Integrable f P := by
    apply (integrable_const (2*q)).mono' hm.aestronglyMeasurable
    exact ae_of_all _ (fun ω ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (hb ω).1] using (hb ω).2)
  have hnn : 0 ≤ᵐ[P] f := ae_of_all _ (fun ω ↦ (hb ω).1)
  refine ⟨s,hi,(mul_le_mul_of_nonneg_left hp.le hq).trans (mul_meas_ge_le_integral_of_nonneg hnn hi q),?_⟩
  apply le_csInf
  · refine ⟨2*q,by positivity,?_⟩
    rw [show {ω | f ω ≤ 2*q} = univ from eq_univ_of_forall fun ω ↦ (hb ω).2,probReal_univ]
    linarith
  · intro z hz
    by_contra! hh
    have sub : {ω | q ≤ f ω} ⊆ {ω | f ω ≤ z}ᶜ := fun _ h₁ h₂ ↦ (not_le.mpr hh) (h₁.trans h₂)
    have h := measureReal_mono (μ:=P) sub
    rw [probReal_compl_eq_one_sub (measurableSet_le hm measurable_const)] at h
    linarith only [h,hp,hz.2]

private theorem expectation_separation (hn : 0<n) :
    1/(32*Real.sqrt n) ≤ separation n (1/8)*(1/8) := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hN : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by linarith)
  have h1 : 1/Real.sqrt n ≤ 1 := (div_le_one hN).mpr (Real.one_le_sqrt.mpr hn')
  have hl : 1 ≤ Real.log (1/(1/8 : ℝ)) := by
    have hr := log_inverse_lower (by norm_num : (0:ℝ)<1/8) le_rfl
    have hI := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    have h8 : Real.log (8:ℝ) = 3*Real.log 2 := by convert Real.log_pow (2:ℝ) 3 using 1; norm_num
    norm_num at hI
    linarith
  have h2 : 1/Real.sqrt n ≤ Real.sqrt (Real.log (1/(1/8:ℝ))/n) := by
    rw [Real.sqrt_div (by linarith)]
    exact div_le_div_of_nonneg_right (Real.one_le_sqrt.mpr hl) hN.le
  unfold separation
  convert mul_le_mul_of_nonneg_right (le_min h1 h2) (by norm_num : (0:ℝ)≤1/32) using 1 <;> ring

theorem rates (a : FullProcedure g.problem.publicInput n) (hn : 0<n) (hδ : 0<δ) (hd : δ≤1/8) :
    (∃ s : Bool, let t := sideBias (chosen n (1/8)) s
                 g.B*g.k/(32*Real.sqrt n) ≤ ∫ ω, g.gap a t ω ∂g.experiment a t) ∧
    (∃ s : Bool, let t := sideBias (chosen n δ) s
                 g.B*g.k*min 1 (Real.sqrt (Real.log (Real.exp 1/δ)/n))/8 ≤
                   SmallStep.upperQuantile (g.experiment a t) (g.gap a t) δ) := by
  obtain ⟨s,_,he,_⟩ := g.performance a hn (by norm_num : (0:ℝ)<1/8) le_rfl
  obtain ⟨b,_,_,hq⟩ := g.performance a hn hδ hd
  refine ⟨⟨s,le_trans ?_ he⟩,⟨b,le_trans ?_ hq⟩⟩
  · change _ ≤ g.B*g.k*separation n (1/8)*(1/8)
    convert mul_le_mul_of_nonneg_left (expectation_separation hn) (mul_nonneg g.Bpos.le g.kpos.le) using 1 <;> ring
  · change _ ≤ g.B*g.k*separation n δ
    convert mul_le_mul_of_nonneg_left (separation_rate hn hδ hd) (mul_nonneg g.Bpos.le g.kpos.le) using 1; ring

end Witness
end LastIterate.HingeExperiment
