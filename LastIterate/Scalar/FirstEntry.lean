module
public import LastIterate.Scalar.KernelMeans

/-! Partition by the first entry strictly before the terminal time. At an
entry the stationary comparison bound is used once, for the remaining
horizon. The disjoint first-entry branches do not incur n failure budgets. -/
@[expose] public section
namespace LastIterate.Scalar.Chain
open MeasureTheory Set
variable {S Z : Type*} [MeasurableSpace S] [MeasurableSpace Z]
variable {T : S → Z → S} {A : Set S} (μ : Measure Z) [IsProbabilityMeasure μ]

def avoids (T : S → Z → S) (A : Set S) : (n : ℕ) → S → (Fin n → Z) → Prop
  | 0,_,_ => True
  | n+1,x,z => x∉A ∧ avoids T A n (T x (z 0)) (fun i ↦ z i.succ)

theorem avoids_meas (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet {q : S × (Fin n → Z) | avoids T A n q.1 q.2} := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    have hstep : Measurable (fun q : S × (Fin (n+1) → Z) ↦ T q.1 (q.2 0)) :=
      hT.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
    exact (measurable_fst hA.compl).inter ((hstep.prodMk (Measurable.of_eval fun i : Fin n ↦
      (measurable_pi_apply i.succ).comp measurable_snd)) ih)

noncomputable def miss (T : S → Z → S) (A : Set S) (n : ℕ) (x : S) :=
  (law μ n).real {z | avoids T A n x z}

theorem miss_succ (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (hA : MeasurableSet A)
    (x : S) (hx : x∉A) (n : ℕ) :
    miss μ T A (n+1) x = ∫ t,miss μ T A n (T x t) ∂μ := by
  let B := {q : Z × (Fin n → Z) | avoids T A n (T x q.1) q.2}
  have hB : MeasurableSet B := ((hT.comp (measurable_const.prodMk measurable_fst)).prodMk measurable_snd) (avoids_meas hT hA n)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) ↦ Z) 0
  have hp : MeasurePreserving e (law μ (n+1)) (μ.prod (law μ n)) := measurePreserving_piFinSuccAbove .. 
  have hs (z : Fin (n+1) → Z) : e z = (z 0,fun i : Fin n ↦ z i.succ) := by ext <;> simp [e,Fin.tail]
  have he : {z | avoids T A (n+1) x z} = e ⁻¹' B := by ext z; simp [hs,B,avoids,hx]
  rw [miss,he,measureReal_def,hp.measure_preimage hB.nullMeasurableSet]
  change (μ.prod (law μ n)).real B = _
  let f := B.indicator (fun _ ↦ (1:ℝ))
  have hi : Integrable f (μ.prod (law μ n)) := (integrable_const _).indicator hB
  calc _ = ∫ q,f q ∂μ.prod (law μ n) := (integral_indicator_one hB).symm
       _ = _ := (integral_prod _ hi).trans (by
         apply integral_congr_ae; apply Filter.Eventually.of_forall; intro t
         let B' := {z | avoids T A n (T x t) z}
         have hB' : MeasurableSet B' := (measurable_const.prodMk measurable_id) (avoids_meas hT hA n)
         exact integral_indicator_one hB')

theorem miss_meas (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (hA : MeasurableSet A) (n : ℕ) :
    Measurable (miss μ T A n) := by
  let B := {q : S × (Fin n → Z) | avoids T A n q.1 q.2}
  have he : miss μ T A n = fun x ↦ ∫ z,B.indicator (fun _ ↦ (1:ℝ)) (x,z) ∂law μ n := by
    funext x
    exact (integral_indicator_one ((measurable_const (a:=x) |>.prodMk measurable_id) (avoids_meas hT hA n))).symm
  rw [he]
  exact (measurable_const.indicator (avoids_meas hT hA n)).stronglyMeasurable.integral_prod_right'.measurable

theorem first_entry_bound {g : S → ℝ} (hm : Measurable g) (hg : ∀ x, 0≤g x ∧ g x≤1)
    (hT : Measurable (fun q : S × Z ↦ T q.1 q.2)) (hA : MeasurableSet A) {q : ℝ} (hq : 0≤q)
    (hentry : ∀ x∈A,∀ j,mean μ T g j x ≤ q) (n : ℕ) (x : S) :
    mean μ T g n x ≤ miss μ T A n x + q := by
  have hb (x : S) : ‖g x‖≤1 := (abs_of_nonneg (hg x).1).trans_le (hg x).2
  induction n generalizing x with
  | zero => simpa [mean_zero,miss,avoids] using (show g x≤1+q by linarith only [(hg x).2,hq])
  | succ n ih =>
    by_cases hx : x∈A
    · exact (hentry x hx _).trans (le_add_of_nonneg_left measureReal_nonneg)
    · rw [mean_first μ hm hb hT n x,miss_succ μ hT hA x hx n]
      have hs : Measurable (T x) := hT.comp (measurable_const.prodMk measurable_id)
      have hI : Integrable (fun t ↦ mean μ T g n (T x t)) μ :=
        (integrable_const 1).mono' ((mean_meas μ hm hT n).comp hs).aestronglyMeasurable
        (.of_forall fun t ↦ mean_bound μ hb n _)
      have hJ : Integrable (fun t ↦ miss μ T A n (T x t)) μ := (integrable_const 1).mono'
        ((miss_meas μ hT hA n).comp hs).aestronglyMeasurable (.of_forall fun t ↦
          (abs_of_nonneg (show 0≤miss μ T A n (T x t) from measureReal_nonneg)).trans_le measureReal_le_one)
      calc _ ≤ ∫ t, miss μ T A n (T x t)+q ∂μ := integral_mono hI (hJ.add (integrable_const q)) (fun t ↦ ih _)
           _ = _ := by rw [integral_add hJ (integrable_const q)]; simp

end LastIterate.Scalar.Chain
