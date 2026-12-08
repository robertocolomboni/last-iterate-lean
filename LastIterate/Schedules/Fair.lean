module
public import LastIterate.Schedules.BlockMoments
import all LastIterate.Schedules.Walk
import all LastIterate.Schedules.Coupling

/-! Order and exact symmetry of the projected fair chain, including the
mean and tail calculations at 4248–4252 and 4290–4297. -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory AffineTesting Signs
open scoped BigOperators
variable {n : ℕ}

theorem walk_congr (x D : ℝ) {γ η : ℕ → ℝ} {z w : ℕ → Bool} {t : ℕ}
    (hγ : ∀ i<t, γ i=η i) (hz : ∀ i<t, z i=w i) :
    walk D x γ z t = walk D x η w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [walk,ih (fun i hi ↦ hγ i (by omega)) (fun i hi ↦ hz i (by omega)),hγ t (by omega),hz t (by omega)]

theorem terminal_reflect (x : ℝ) (γ : ℕ → ℝ) (z : Fin n → Bool) :
    terminal (1-x) γ (fun i ↦ !(z i)) = 1-terminal x γ z := by
  apply Eq.trans _ (walk_reflect x γ (readSign z) n)
  exact walk_congr _ _ (fun _ _ ↦ rfl) (fun i hi ↦ by simp [readSign,hi])

theorem integral_push {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {P : Measure X} {Q : Measure Y}
    {f : X → Y} (hf : MeasurePreserving f P Q) (g : Y → ℝ) (hg : Measurable g) :
    (∫ x,g (f x) ∂P) = ∫ y,g y ∂Q := by
  rw [← hf.map_eq,integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

theorem fair_half (γ : ℕ → ℝ) (hγ : ∀ i,0≤γ i) {x : ℝ} (hx : 1/2 ≤ x) (n : ℕ) :
    1/2 ≤ (iid fair n).real {z | 1/2 ≤ terminal x γ z} ∧
    1/2 ≤ ∫ z, terminal x γ z ∂iid fair n := by
  let P := iid fair n
  let W := terminal (n:=n) (1/2) γ
  let F := fun z : Fin n → Bool ↦ fun i ↦ !(z i)
  have he (z : Fin n → Bool) : W (F z) = 1-W z := by
    simpa only [show 1-(1/2:ℝ)=1/2 by norm_num] using terminal_reflect (1/2) γ z
  have hmono (z : Fin n → Bool) : W z ≤ terminal x γ z := walk_mono hx hγ _ _ (fun _ _ ↦ le_rfl)
  let A := {z | 1/2≤W z}
  let B := {z | W z≤1/2}
  have hB : F ⁻¹' A = B := by ext z; change (1/2 ≤ W (F z)) ↔ W z ≤ 1/2; rw [he]; constructor <;> intro h <;> linarith
  have hp := preimage_real (fair_flip n) (E:=A) (Set.to_countable _).measurableSet
  change P.real (F ⁻¹' A) = P.real A at hp
  rw [hB] at hp
  have hun : A ∪ B = univ := eq_univ_of_forall (fun z ↦ le_total (1/2) (W z))
  have hsum := measureReal_union_le (μ:=P) A B
  rw [hun,probReal_univ,hp] at hsum
  constructor
  · exact (show 1/2 ≤ P.real A by linarith).trans (measureReal_mono (fun z hz ↦ le_trans hz (hmono z)))
  · have hi := integral_push (fair_flip n) W (measurable_of_finite _)
    change (∫ z, W (F z) ∂P) = ∫ z,W z ∂P at hi
    simp only [he] at hi
    rw [integral_sub (integrable_const _) Integrable.of_finite,integral_const,probReal_univ,one_smul] at hi
    exact (show 1/2 ≤ ∫ z,W z ∂P by linarith).trans (integral_mono Integrable.of_finite Integrable.of_finite hmono)

theorem expected_distance {x : ℝ} (hx : x∈Icc (0:ℝ) 1) (γ : ℕ → ℝ) (hγ : ∀ i,0≤γ i)
    (r q : Bias) (n : ℕ) :
    |(∫ z,terminal x γ z ∂iid r n) - ∫ z,terminal x γ z ∂iid q n| ≤
      |r.val-q.val| * ∑ i : Fin n,γ i.val := by
  let W := terminal (n:=n) x γ
  let Y (b : Bias) (u : Fin n → ℝ) := W (signs (fun _ ↦ b) u)
  have he (b : Bias) : (∫ u,Y b u ∂cube n)=∫ z,W z ∂iid b n :=
    integral_push (signs_map (fun _ ↦ b)) W (measurable_of_finite _)
  have hi (b : Bias) : Integrable (Y b) (cube n) := (signs_map fun _ ↦ b).integrable_comp_of_integrable (g:=W) Integrable.of_finite
  rw [← he r,← he q,← integral_sub (hi r) (hi q)]
  apply (abs_integral_le_integral_abs ..).trans
  apply (uniform_coupling (fun _ : Fin n ↦ r) (fun _ ↦ q) x hx γ hγ).trans_eq
  rw [← Finset.sum_mul,mul_comm]

theorem favorable_half (γ : ℕ → ℝ) (hγ : ∀ i,0≤γ i) (r : Bias) (hr : r.val≤0)
    {x : ℝ} (hx : 1/2≤x) (n : ℕ) : 1/2 ≤ (iid r n).real {z | 1/2 ≤ terminal x γ z} := by
  apply (fair_half γ hγ hx n).1.trans
  let E := {z : Fin n → Bool | 1/2 ≤ terminal x γ z}
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  rw [← preimage_real (signs_map fun _ : Fin n ↦ fair) hE,← preimage_real (signs_map fun _ : Fin n ↦ r) hE]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u hu
  change 1/2 ≤ terminal x γ (signs (fun _ ↦ fair) u) at hu
  change 1/2 ≤ terminal x γ (signs (fun _ ↦ r) u)
  apply hu.trans (walk_mono le_rfl hγ _ _ ?_)
  intro i hi
  simp only [readSign,hi,↓reduceDIte]
  exact draw_mono (show r.val≤fair.val from hr) _

theorem mean_probability {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : Integrable f P) (hm : Measurable f) (h₁ : ∀ ω,f ω≤1)
    {a : ℝ} (_ha : a ≤ 1) :
    (∫ ω,f ω ∂P) ≤ a+(1-a)*P.real {ω | a ≤ f ω} := by
  let E := {ω | a≤f ω}
  have hE : MeasurableSet E := measurableSet_le measurable_const hm
  let I := E.indicator (fun _ ↦ 1-a)
  have hi : Integrable I P := (integrable_const _).indicator hE
  have h (ω) : f ω ≤ a+I ω := by
    by_cases hω : ω ∈ E
    · simpa [I,hω] using h₁ ω
    · have hω' : f ω < a := lt_of_not_ge hω
      simpa [I,hω] using hω'.le
  have hh := integral_mono hf ((integrable_const a).add hi) h
  change (∫ x,f x ∂P) ≤ ∫ x,a+I x ∂P at hh
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul] at hh
  simpa only [I,integral_indicator_const _ hE,smul_eq_mul,mul_comm (P.real E)] using hh

theorem tail_finish (r : Bias) (hr : 0≤r.val) (γ : ℕ → ℝ) (hγ : ∀ i,0≤γ i) {x : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (hhalf : 1/2≤x) (ht : r.val*(∑ i : Fin n,γ i.val)≤1/16) :
    7/16 ≤ (∫ z,terminal x γ z ∂iid r n) ∧ 1/4 ≤ (iid r n).real {z | 1/4≤terminal x γ z} := by
  have h := expected_distance hx γ hγ fair r n
  rw [show |fair.val-r.val|=r.val by simp [fair,abs_of_nonneg hr]] at h
  have he := (le_abs_self _).trans (h.trans ht)
  have hh := (fair_half γ hγ hhalf n).2
  have hmean : 7/16 ≤ ∫ z,terminal x γ z ∂iid r n := by linarith
  have hprob := mean_probability (iid r n) (f:=terminal x γ) Integrable.of_finite (measurable_of_finite _)
    (fun z ↦ (walk_mem hx γ (readSign z) n).2) (by norm_num : (1/4:ℝ)≤1)
  exact ⟨hmean,by linarith only [hmean,hprob]⟩

end LastIterate.Schedules
