module
public import LastIterate.OraclePanel.Kernel
public import LastIterate.OraclePanel.Motion
public import LastIterate.Panel.LocalExposure
/-! Conditional vector exposure and predictable scalar products for the
one-update oracle law. A two-norm cutoff only changes null sections. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped RealInnerProductSpace BigOperators
variable {d k : ℕ}
noncomputable def slope (g : RowVector d) (a : Packet d k) :=
  if ‖a.1-g‖≤2 then a.1-g else 0

theorem slope_measurable : Measurable (fun q : RowVector d × Packet d k ↦ slope q.1 q.2) :=
  (measurable_fst.comp measurable_snd |>.sub measurable_fst).ite
    (measurableSet_le (measurable_fst.comp measurable_snd |>.sub measurable_fst).norm measurable_const) measurable_const
theorem slope_bound (g : RowVector d) (a : Packet d k) : ‖slope g a‖≤2 := by dsimp [slope];split <;> simp_all
theorem slope_fixed (g : RowVector d) : Measurable (slope (k:=k) g) :=
  (measurable_fst.sub measurable_const).ite (measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const) measurable_const

variable {ν : Measure (Packet d k)} [IsProbabilityMeasure ν] {g : RowVector d} {m : Fin k → ℝ}
theorem LawSpec.norm_mean (S : LawSpec ν g m) : ‖g‖≤1 := by
  rw [←S.mean_slope];simpa using norm_integral_le_of_norm_le (f:=Prod.fst) (integrable_const (μ:=ν) (1:ℝ)) S.slope_cap
theorem LawSpec.slope_eq (S : LawSpec ν g m) : slope g =ᵐ[ν] fun a ↦ a.1-g := by
  filter_upwards [S.slope_cap] with a ha
  exact ite_eq_left ((norm_sub_le ..).trans (by linarith only [ha,S.norm_mean]))
theorem LawSpec.slope_mean (S : LawSpec ν g m) : (∫ a,slope g a ∂ν)=0 := by
  rw [integral_congr_ae S.slope_eq,integral_sub S.slope_integrable (integrable_const _),S.mean_slope];simp

variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω} [IsProbabilityMeasure P]
set_option maxHeartbeats 800000 in
theorem vector_window (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Packet d k) (U : Ω → A)
    (κ : Kernel A (Packet d k)) [IsMarkovKernel κ] {s j : ℕ} (hj : 0<j) (hU : Measurable[ℱ s] U)
    (hX : ∀ i<j,Measurable[ℱ (s+i+1)] (X (s+i)))
    (hκ : ∀ i<j,newLaw P ℱ X (s+i)=ᵐ[P] fun w ↦ κ (U w))
    (g : Ω → RowVector d) (hg : Measurable[ℱ s] g) (m : Ω → Fin k → ℝ)
    (hLaw : ∀ᵐ w ∂P,LawSpec (κ (U w)) (g w) (m w)) {u : ℝ} (hu : 2≤u) :
    let B := {w | 16*sqrt ((j:ℝ)*u)≤‖∑ i:Fin j,slope (g w) (X (s+i.val) w)‖}
    MeasurableSet[ℱ (s+j)] B ∧ CondSmall P (ℱ s) B (exp (-u)) := by
  intro B
  let f (q : Ω × (Fin j → Packet d k)) := 16*sqrt ((j:ℝ)*u)≤‖∑ i:Fin j,slope (g q.1) (q.2 i)‖
  let T := {q | f q}
  have ht : MeasurableSet[(ℱ s).prod inferInstance] T := by
    let : MeasurableSpace Ω := ℱ s
    exact measurableSet_le measurable_const (Finset.measurable_fun_sum (Finset.univ : Finset (Fin j)) (fun i _ ↦ (slope_measurable (k:=k)).comp
      ((hg.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))).norm
  let Y := T.indicator (fun _ ↦ (1:ℝ))
  have hY : Measurable[(ℱ s).prod inferInstance] Y := measurable_const.indicator ht
  have hb q : ‖Y q‖≤1 := by dsimp [Y];rw [Set.indicator_apply];split <;> norm_num
  have hh := kernel_block ℱ X U κ s j hU hX hκ j le_rfl Y hY hb
  have he : (fun w ↦ Y (w,fun i : Fin j ↦ X (s+i.val) w))=B.indicator (fun _ ↦ (1:ℝ)) := by
    funext w;by_cases h : f (w,fun i : Fin j ↦ X (s+i.val) w) <;> simp [Y,T,B,f] at *
    all_goals simp_all
  rw [he] at hh
  refine ⟨?_,?_⟩
  · let : MeasurableSpace Ω := ℱ (s+j)
    exact measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun i _ ↦ slope_measurable.comp
      ((hg.mono (ℱ.mono (by omega)) le_rfl).prodMk ((hX i.val i.isLt).mono (ℱ.mono (by omega)) le_rfl)))).norm
  · filter_upwards [hh,hLaw] with w hw hl
    rw [hw]
    have he' : (fun z ↦ Y (w,z))=(Prod.mk w ⁻¹' T).indicator (fun _ ↦ (1:ℝ)) := by
      funext z;by_cases h : (w,z)∈T <;> simp [Y,h]
    rw [he',integral_indicator_const _ (measurable_prodMk_left ht)]
    simp only [smul_eq_mul,mul_one]
    change (Measure.pi (fun _ : Fin j ↦ κ (U w))).real {z | 16*sqrt ((j:ℝ)*u)≤‖∑ i:Fin j,slope (g w) (z i)‖}≤_
    exact Exposure.vector_sum_tail (κ (U w)) (slope_fixed (g w)) (slope_bound (g w)) hl.slope_mean j hj hu

theorem predictable_slope (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → Packet d k) (U : Ω → A)
    (κ : Kernel A (Packet d k)) [IsMarkovKernel κ] {s₀ s j n : ℕ} (hs : s₀≤s) (hj : 0<j) (hn : s+j≤n)
    (hX : ∀ i<j,Measurable[ℱ (s+i+1)] (X (s+i)))
    (hκ : ∀ i<j,newLaw P ℱ X (s+i)=ᵐ[P] fun w ↦ κ (U w))
    (g : Ω → RowVector d) (hg : Measurable[ℱ s] g) (m : Ω → Fin k → ℝ)
    (hLaw : ∀ᵐ w ∂P,LawSpec (κ (U w)) (g w) (m w))
    (δ : ℕ → Ω → RowVector d) (hm : ∀ l<j,Measurable[ℱ (s+l)] (δ l)) (hδ : ∀ l<j,∀ w,‖δ l w‖≤2)
    {R u : ℝ} (hR : 0<R) (hu : 0<u) :
    let Y l w := -⟪slope (g w) (X (s+l) w),δ l w⟫
    let D l := {w | ‖δ l w‖≤R}
    let B := {w | (2*R)*sqrt (2*j*u)≤∑ l∈Finset.range j,(D l).indicator (Y l) w}
    MeasurableSet[ℱ n] B ∧ CondSmall P (ℱ s₀) B (exp (-u)) := by
  intro Y D B
  have hmY l (hl:l<j) : Measurable[ℱ (s+l+1)] (Y l) :=
    ((slope_measurable.comp ((hg.mono (ℱ.mono (by omega)) le_rfl).prodMk (hX _ hl))).inner
      (𝕜:=ℝ) ((hm _ hl).mono (ℱ.mono (Nat.le_succ _)) le_rfl)).neg
  have hb l (hl:l<j) w (a : Packet d k) : |-⟪slope (g w) a,δ l w⟫|≤4 := by
    rw [abs_neg];exact (abs_real_inner_le_norm ..).trans (by
      simpa only [show (2:ℝ)*2=4 by norm_num] using mul_le_mul (slope_bound (g w) a) (hδ _ hl w) (norm_nonneg _) (by norm_num : (0:ℝ)≤2))
  apply stopped_scalar ℱ hs hj hn Y D hmY
  · intro l hl;exact Integrable.of_bound ((hmY _ hl).mono (ℱ.le _) le_rfl).aestronglyMeasurable 4 (.of_forall fun w ↦ hb l hl w _)
  · intro l hl
    let f (q : Ω × Packet d k) := -⟪slope (g q.1) q.2,δ l q.1⟫
    have hf : Measurable[(ℱ (s+l)).prod inferInstance] f := ((slope_measurable.comp
      (((hg.mono (ℱ.mono (by omega)) le_rfl).comp measurable_fst).prodMk measurable_snd)).inner (𝕜:=ℝ)
        ((hm _ hl).comp measurable_fst)).neg
    have h := step_from_kernel ℱ X U κ (s+l) ((hX _ hl).mono (ℱ.le _) le_rfl) (hκ _ hl) f hf ⟨4,fun q ↦ hb _ hl _ _⟩
    refine h.trans ?_
    filter_upwards [hLaw] with w hw
    have hi := Integrable.of_bound (μ:=κ (U w)) (slope_fixed (g w)).aestronglyMeasurable
      2 (.of_forall (slope_bound (g w)))
    change (∫ a,-⟪slope (g w) a,δ l w⟫ ∂κ (U w))=0
    have he : (fun a : Packet d k ↦ -⟪slope (g w) a,δ l w⟫)=(fun a ↦ -⟪δ l w,slope (g w) a⟫) :=
      funext fun a ↦ congrArg Neg.neg (real_inner_comm _ _)
    rw [he,integral_neg,integral_inner hi,hw.slope_mean];simp
  · intro l hl
    let : MeasurableSpace Ω := ℱ (s+l)
    exact measurableSet_le (hm _ hl).norm measurable_const
  · positivity
  · exact hu
  · intro l _;apply Eventually.of_forall;intro w hw
    change |-⟪_,_⟫|≤_
    rw [abs_neg]
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul (slope_bound _ _) hw (norm_nonneg _) (by norm_num))
end LastIterate.OraclePanel
