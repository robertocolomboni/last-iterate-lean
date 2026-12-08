module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-! The comparison chains are constructed on finite iid products. Removing
the first coordinate gives the monotone coupling; exposing the last gives
the fresh sample in the descent inequality. -/
@[expose] public section
namespace LastIterate.Scalar.Chain
open MeasureTheory
variable {S Z : Type*}

def run (T : S → Z → S) : (n : ℕ) → S → (Fin n → Z) → S
  | 0,x,_ => x
  | n+1,x,z => T (run T n x (fun i ↦ z i.castSucc)) (z (Fin.last n))

theorem run_first (T : S → Z → S) (n : ℕ) (x : S) (z : Fin (n+1) → Z) :
    run T (n+1) x z = run T n (T x (z 0)) (fun i ↦ z i.succ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change T (run T (n+1) x (fun i ↦ z i.castSucc)) _ = T (run T n _ _) _
    rw [ih]; rfl

theorem run_mono [Preorder S] {T : S → Z → S} (hm : ∀ z, Monotone (fun x ↦ T x z))
    (n : ℕ) (z : Fin n → Z) : Monotone (fun x ↦ run T n x z) := by
  induction n with
  | zero => exact fun _ _ h ↦ h
  | succ n ih => exact fun x y h ↦ hm _ (ih _ h)

theorem run_floor [Preorder S] {T : S → Z → S} {p b : S} (hb : p≤b)
    (hp : ∀ x z, p≤T x z) (n : ℕ) (z : Fin n → Z) : p≤run T n b z := by
  cases n with
  | zero => exact hb
  | succ n => exact hp _ _

variable [MeasurableSpace S] [MeasurableSpace Z] {T : S → Z → S}
theorem run_meas (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (n : ℕ) :
    Measurable (fun q : S × (Fin n → Z) ↦ run T n q.1 q.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hm : Measurable (fun q : S × (Fin (n+1) → Z) ↦ run T n q.1 (fun i ↦ q.2 i.castSucc)) :=
      ih.comp (measurable_fst.prodMk (Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd))
    exact hT.comp (hm.prodMk ((measurable_pi_apply (Fin.last n)).comp measurable_snd))

variable (μ : Measure Z) [IsProbabilityMeasure μ]
noncomputable abbrev law (n : ℕ) := Measure.pi (fun _ : Fin n ↦ μ)
noncomputable def mean (T : S → Z → S) (g : S → ℝ) (n : ℕ) (x : S) :=
  ∫ z, g (run T n x z) ∂law μ n

omit [MeasurableSpace S] in
theorem mean_zero (T : S → Z → S) (g : S → ℝ) (x : S) : mean μ T g 0 x = g x := by
  simp [mean,run]

theorem mean_last {g : S → ℝ} (hm : Measurable g) {C : ℝ} (hb : ∀ x, ‖g x‖≤C)
    (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (n : ℕ) (x : S) :
    mean μ T g (n+1) x =
      ∫ z, ∫ t,g (T (run T n x z) t) ∂μ ∂law μ n := by
  let f (q : Z × (Fin n → Z)) := g (T (run T n x q.2) q.1)
  have hrun : Measurable (fun q : Z × (Fin n → Z) ↦ run T n x q.2) :=
    (run_meas hT n).comp (measurable_const.prodMk measurable_snd)
  have hi : Integrable f (μ.prod (law μ n)) :=
    (integrable_const C).mono' (hm.comp (hT.comp (hrun.prodMk measurable_fst))).aestronglyMeasurable (.of_forall fun q ↦ hb _)
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) (Fin.last n)).integral_comp' f
  have hs (u : Fin (n+1) → Z) : (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) (Fin.last n)) u =
      (u (Fin.last n),fun i : Fin n ↦ u i.castSucc) := by ext <;> simp [Fin.init]
  simpa only [mean,run,hs,f] using he.trans (integral_prod_symm _ hi)

theorem mean_first {g : S → ℝ} (hm : Measurable g) {C : ℝ} (hb : ∀ x, ‖g x‖≤C)
    (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (n : ℕ) (x : S) :
    mean μ T g (n+1) x = ∫ t, mean μ T g n (T x t) ∂μ := by
  let f (q : Z × (Fin n → Z)) := g (run T n (T x q.1) q.2)
  have hfirst : Measurable (fun q : Z × (Fin n → Z) ↦ T x q.1) :=
    hT.comp (measurable_const.prodMk measurable_fst)
  have hi : Integrable f (μ.prod (law μ n)) := (integrable_const C).mono'
    (hm.comp ((run_meas hT n).comp (hfirst.prodMk measurable_snd))).aestronglyMeasurable (.of_forall fun q ↦ hb _)
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) ↦ μ) 0).integral_comp' f
  have hs (u : Fin (n+1) → Z) : (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Z) 0) u =
      (u 0,fun i : Fin n ↦ u i.succ) := by ext <;> simp [Fin.tail]
  simpa only [mean,run_first T n,hs,f] using he.trans (integral_prod _ hi)

theorem mean_antitone [Preorder S] {g : S → ℝ} (hg : Monotone g) (hm : Measurable g)
    {C : ℝ} (hb : ∀ x, ‖g x‖≤C) (hT : Measurable (fun q : S × Z ↦ T q.1 q.2))
    (hmono : ∀ z, Monotone (fun x ↦ T x z)) {b : S} (htop : ∀ x, x≤b) :
    Antitone (fun n ↦ mean μ T g n b) := by
  apply antitone_nat_of_succ_le; intro n
  rw [mean_first μ hm hb hT]
  have hfirst : Measurable (fun q : Z × (Fin n → Z) ↦ T b q.1) :=
    hT.comp (measurable_const.prodMk measurable_fst)
  have hI : Integrable (fun q : Z × (Fin n → Z) ↦ g (run T n (T b q.1) q.2)) (μ.prod (law μ n)) :=
    (integrable_const C).mono' (hm.comp ((run_meas hT n).comp (hfirst.prodMk measurable_snd))).aestronglyMeasurable
       (.of_forall fun _ ↦ hb _)
  have hi (x : S) : Integrable (fun z ↦ g (run T n x z)) (law μ n) :=
    (integrable_const C).mono' (hm.comp ((run_meas hT n).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
      (.of_forall fun _ ↦ hb _)
  calc _ ≤ ∫ _ : Z, mean μ T g n b ∂μ := integral_mono hI.integral_prod_left (integrable_const _)
           (fun t ↦ integral_mono (hi (T b t)) (hi b) (fun z ↦ hg (run_mono hmono n z (htop _))))
       _ = _ := by simp

end LastIterate.Scalar.Chain
