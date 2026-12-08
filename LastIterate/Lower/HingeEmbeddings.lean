module

public import LastIterate.Lower.HingeExperiment
import all LastIterate.Lower.HingeExperiment
import Mathlib.Tactic.Positivity

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence. -/
public section
namespace LastIterate.HingeExperiment
open WorstCase AffineTesting AffineMinimax Set MeasureTheory Metric
open scoped ENNReal RealInnerProductSpace
variable {d n : ℕ} {D G δ : ℝ}

noncomputable abbrev labelDatum (e : Ambient d) (he : ‖e‖=1) (G : ℝ) (hG : 0<G) (b : Bool) : Datum d G :=
  (⟨G • e,by simp [mem_closedBall,norm_smul,he,abs_of_nonneg hG.le]⟩,b)

theorem interval_hinge (e : Ambient d) (he : ‖e‖=1) (hG : 0<G) (hDG : D*G≤2)
    {x : ℝ} (hx : x ∈ Icc (-(D/2)) (D/2)) (b : Bool) :
    hinge (line 0 e x) (labelDatum e he G hG b) = 1-sign b*G*x := by
  have hscore : ⟪line 0 e x,(labelDatum e he G hG b).1.val⟫ = G*x := by
    simp [line,real_inner_smul_right,real_inner_smul_left,he]
  have hclip : 0≤1-sign b*G*x := by
    rcases hx with ⟨hlo,hhi⟩
    cases b <;> simp [sign] <;> nlinarith only [hDG,mul_le_mul_of_nonneg_left hlo hG.le,mul_le_mul_of_nonneg_left hhi hG.le]
  unfold hinge
  rw [hscore]
  change max (1-sign b*(G*x)) 0 = _
  rw [← mul_assoc,max_eq_left hclip]

noncomputable abbrev intervalWitness (e : Ambient d) (he : ‖e‖=1) (hD : 0<D) (hG : 0<G) (hDG : D*G≤2) :
    Witness d D G where
  o := 0
  e := e
  unit := he
  B := D/2
  Bpos := by positivity
  within := by linarith
  k := G
  kpos := hG
  offset := 1
  encode := labelDatum e he G hG
  decode := Prod.snd
  measurable_decode := measurable_snd
  recover := fun _ ↦ rfl
  on_support := fun _ hx b ↦ interval_hinge e he hG hDG hx b

theorem two_directions (hd : 2≤d) :
    ∃ e f : Ambient d, ‖e‖=1 ∧ ‖f‖=1 ∧ ⟪e,f⟫=0 := by
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i,j] at this; contradiction
  refine ⟨EuclideanSpace.single i 1,EuclideanSpace.single j 1,?_,?_,?_⟩
  · simp [EuclideanSpace.single]
  · simp [EuclideanSpace.single]
  · exact (EuclideanSpace.orthonormal_single (𝕜:=ℝ) (ι:=Fin d)).inner_eq_zero hij

noncomputable abbrev factor (G : ℝ) := G/Real.sqrt 2
noncomputable abbrev vector (e f : Ambient d) (G : ℝ) (b : Bool) := factor G • (sign b • e - f)

theorem vector_norm (e f : Ambient d) (he : ‖e‖=1) (hf : ‖f‖=1) (hef : ⟪e,f⟫=0)
    (hG : 0<G) (b : Bool) : ‖vector e f G b‖ = G := by
  have h₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsign : |sign b|=1 := by cases b <;> norm_num [sign]
  have hsq : ‖sign b • e-f‖^2=2 := by
    rw [norm_sub_sq_real,real_inner_smul_left,hef,norm_smul,Real.norm_eq_abs,hsign,he,hf]; norm_num
  have heq : ‖sign b • e-f‖ = Real.sqrt 2 := (sq_eq_sq₀ (norm_nonneg _) h₂.le).mp (hsq.trans (Real.sq_sqrt (by norm_num)).symm)
  rw [vector,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hG h₂),heq]
  exact div_mul_cancel₀ G h₂.ne'

noncomputable abbrev featureDatum (e f : Ambient d) (he : ‖e‖=1) (hf : ‖f‖=1) (hef : ⟪e,f⟫=0)
    (G : ℝ) (hG : 0<G) (b : Bool) : Datum d G :=
  (⟨vector e f G b,by simp [mem_closedBall,vector_norm e f he hf hef hG b]⟩,true)

theorem vector_first (e f : Ambient d) (he : ‖e‖=1) (hef : ⟪e,f⟫=0) (G : ℝ) (b : Bool) :
    ⟪e,vector e f G b⟫ = factor G*sign b := by
  simp [vector,inner_sub_right,real_inner_smul_right,he,hef]

noncomputable def decodeFeature (e : Ambient d) (z : Datum d G) : Bool :=
  if 0 < ⟪e,(z.1 : Ambient d)⟫ then true else false

theorem measurable_decodeFeature (e : Ambient d) : Measurable (decodeFeature (G:=G) e) :=
  Measurable.ite (measurableSet_lt measurable_const
    ((continuous_const.inner continuous_id).measurable.comp (measurable_subtype_coe.comp measurable_fst))) measurable_const measurable_const

theorem decode_vector (e f : Ambient d) (he : ‖e‖=1) (hf : ‖f‖=1) (hef : ⟪e,f⟫=0) (hG : 0<G) (b : Bool) :
    decodeFeature e (featureDatum e f he hf hef G hG b)=b := by
  change (if 0 < ⟪e,vector e f G b⟫ then true else false)=b
  rw [vector_first e f he hef]
  have hk : 0 < factor G := by dsimp [factor]; positivity
  cases b <;> simp [sign,hk,hk.le]

theorem plane_hinge (e f : Ambient d) (he : ‖e‖=1) (hf : ‖f‖=1) (hef : ⟪e,f⟫=0)
    (hG : 0<G) {x : ℝ} (hx : x ∈ Icc (-D) D) (b : Bool) :
    hinge (line (D • f) e x) (featureDatum e f he hf hef G hG b) =
      1+factor G*D-sign b*factor G*x := by
  have hfe : ⟪f,e⟫=0 := (real_inner_comm e f).trans hef
  have hs : ⟪line (D•f) e x,vector e f G b⟫ = factor G*(sign b*x-D) := by
    simp [vector,line,inner_sub_right,inner_add_left,real_inner_smul_right,real_inner_smul_left,
      he,hf,hef,hfe]; ring
  change max (1-sign true*⟪line (D•f) e x,vector e f G b⟫) 0 = _
  rw [hs]
  have hx' : sign b*x ≤ D := by cases b <;> simp [sign] <;> linarith [hx.1,hx.2]
  have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ factor G by dsimp [factor]; positivity) (sub_nonpos.mpr hx')
  rw [show sign true=1 by rfl,one_mul]
  rw [max_eq_left (by linarith)]; ring

noncomputable abbrev planeWitness (e f : Ambient d) (he : ‖e‖=1) (hf : ‖f‖=1) (hef : ⟪e,f⟫=0)
    (hD : 0<D) (hG : 0<G) : Witness d D G where
  o := D • f
  e := e
  unit := he
  B := D
  Bpos := hD
  within := le_rfl
  k := factor G
  kpos := by dsimp [factor]; positivity
  offset := 1+factor G*D
  encode := featureDatum e f he hf hef G hG
  decode := decodeFeature e
  measurable_decode := measurable_decodeFeature e
  recover := decode_vector e f he hf hef hG
  on_support := fun _ hx b ↦ plane_hinge e f he hf hef hG hx b

end LastIterate.HingeExperiment
