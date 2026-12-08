module
public import LastIterate.Schedules.Fair
import all LastIterate.Schedules.Fair
import all LastIterate.Schedules.Walk
import all LastIterate.Schedules.Coupling

/-! Exact prefix/block splitting and conditioning on the first visit to
[1/2,1]. All variables are actual finite product coordinates (4281–4297). -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory AffineTesting Signs
open scoped BigOperators
variable {m n : ℕ}

theorem product_sections {U X : Type*} [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (F : Set (U×X)) (hF : MeasurableSet F) :
    (ν.prod μ).real F = ∫ u, μ.real (Prod.mk u ⁻¹' F) ∂ν := by
  rw [measureReal_def,Measure.prod_apply hF,← integral_toReal (measurable_measure_prodMk_left hF).aemeasurable
    (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  rfl

theorem append_map (r : Fin (m+n) → Bias) :
    MeasurePreserving (Fin.appendEquiv (α:=Bool) m n)
      ((productLaw (fun i ↦ r (i.castAdd n))).prod (productLaw fun i ↦ r (i.natAdd m))) (productLaw r) := by
  let e := Fin.appendEquiv (α:=Bool) m n
  refine ⟨measurable_of_finite _,Measure.ext_of_singleton fun z ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hpre : e ⁻¹' {z} = {e.symm z} := by ext p; exact e.eq_symm_apply.symm
  rw [hpre,← singleton_prod_singleton,Measure.prod_prod]
  simp only [productLaw,Measure.pi_singleton,Fin.prod_univ_add]
  rfl

theorem cons_map (r : Bias) (n : ℕ) :
    MeasurePreserving (fun p : Bool × (Fin n → Bool) ↦ Fin.cons p.1 p.2)
      ((signLaw r).prod (iid r n)) (iid r (n+1)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)
  refine ⟨measurable_of_finite _,Measure.ext_of_singleton fun z ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have hp : (fun p : Bool × (Fin n → Bool) ↦ Fin.cons p.1 p.2) ⁻¹' {z} = {e.symm z} := by
    change e ⁻¹' {z} = {e.symm z}
    ext p; exact e.eq_symm_apply.symm
  rw [hp,← singleton_prod_singleton,Measure.prod_prod]
  simp only [iid,productLaw,Measure.pi_singleton,Fin.prod_univ_succ]
  rfl

theorem cons_sections (r : Bias) (F : Set (Fin (n+1) → Bool)) :
    (iid r (n+1)).real F = ∫ b, (iid r n).real {z | Fin.cons b z ∈ F} ∂signLaw r := by
  rw [← preimage_real (cons_map r n) (Set.to_countable F).measurableSet]
  exact product_sections _ _ _ (Set.to_countable _).measurableSet

theorem walk_split (D x : ℝ) (γ : ℕ → ℝ) (z : ℕ → Bool) (a k : ℕ) :
    walk D x γ z (a+k) = walk D (walk D x γ z a) (fun j ↦ γ (a+j)) (fun j ↦ z (a+j)) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun y ↦ clip D (y+γ (a+k)*sign (z (a+k)))) ih

theorem walk_cons (x : ℝ) (γ : ℕ → ℝ) (b : Bool) (z : Fin n → Bool) {k : ℕ} (hk : k≤n) :
    walk 1 x γ (readSign (Fin.cons b z)) (k+1) =
      walk 1 (clip 1 (x+γ 0*sign b)) (fun j ↦ γ (j+1)) (readSign z) k := by
  have he : walk 1 x γ (readSign (Fin.cons b z)) 1 = clip 1 (x+γ 0*sign b) := by simp [walk,readSign]
  rw [Nat.add_comm k 1,walk_split,he]
  apply walk_congr
  · intro i _; rw [Nat.add_comm]
  · intro i hi
    have h : i<n := by omega
    have hs : 1+i < n+1 := by omega
    simp only [readSign,hs,h,↓reduceDIte]
    change (Fin.cons b z : Fin (n+1) → Bool) ⟨1+i,hs⟩ = z ⟨i,h⟩
    rw [show (⟨1+i,hs⟩ : Fin (n+1)) = (⟨i,h⟩ : Fin n).succ by ext; simp [Nat.add_comm]]
    exact Fin.cons_succ .. 

theorem terminal_append (x : ℝ) (γ : ℕ → ℝ) (z : Fin m → Bool) (w : Fin n → Bool) :
    terminal x γ (Fin.append z w) = terminal (terminal x γ z) (fun j ↦ γ (m+j)) w := by
  rw [terminal,walk_split]
  have hf : walk 1 x γ (readSign (Fin.append z w)) m = terminal x γ z := by
    apply walk_congr _ _ (fun _ _ ↦ rfl)
    intro i hi
    have hh : i<m+n := by omega
    simp only [readSign,hi,hh,↓reduceDIte]
    exact Fin.append_left z w ⟨i,hi⟩
  rw [hf]
  apply walk_congr _ _ (fun _ _ ↦ rfl)
  intro i hi
  have h : m+i<m+n := by omega
  simp only [readSign,hi,h,↓reduceDIte]
  exact Fin.append_right z w ⟨i,hi⟩

def visit (x : ℝ) (γ : ℕ → ℝ) (n : ℕ) := {z : Fin n → Bool | ∃ k≤n, 1/2≤walk 1 x γ (readSign z) k}
theorem visit_cons {x : ℝ} (hx : x<1/2) (γ : ℕ → ℝ) (b : Bool) (z : Fin n → Bool) :
    Fin.cons b z ∈ visit x γ (n+1) ↔ z ∈ visit (clip 1 (x+γ 0*sign b)) (fun j ↦ γ (j+1)) n := by
  constructor
  · rintro ⟨k,hk,hp⟩
    cases k with
    | zero => exact (not_le.mpr hx hp).elim
    | succ i => exact ⟨i,by omega,by rwa [walk_cons _ _ _ _ (by omega)] at hp⟩
  · rintro ⟨k,hk,hp⟩
    exact ⟨k+1,by omega,by rwa [walk_cons _ _ _ _ hk]⟩

theorem weighted_sum_visits {x : ℝ} (hx : 0≤x) (γ : ℕ → ℝ) (z : Fin n → Bool)
    (hB : 1/2 ≤ signedSum (fun i ↦ γ i.val) z) : z ∈ visit x γ n := by
  by_contra hh
  have low (i : ℕ) (hi : i≤n) : walk 1 x γ (readSign z) i < 1/2 := lt_of_not_ge (fun h ↦ hh ⟨i,hi,h⟩)
  have hsum (i : ℕ) (hi : i≤n) : x+∑ j ∈ Finset.range i, sign (readSign z j)*γ j ≤ walk 1 x γ (readSign z) i := by
    induction i with
    | zero => simp [walk]
    | succ i ih =>
      have hh := low (i+1) hi
      change min (max _ 0) 1 < 1/2 at hh
      have hm := (min_lt_iff.mp hh).resolve_right (by norm_num)
      rw [walk,clip,min_eq_left (le_trans hm.le (by norm_num)),Finset.sum_range_succ]
      exact (show x+(_+_ ) ≤ walk 1 x γ (readSign z) i+γ i*sign (readSign z i) by linarith only [ih (by omega)]).trans (le_max_left _ _)
  have hterm := hsum n le_rfl
  rw [← Fin.sum_univ_eq_sum_range] at hterm
  simp only [readSign,Fin.isLt,↓reduceDIte] at hterm
  change 1/2 ≤ ∑ i,sign (z i)*γ i.val at hB
  linarith only [low n le_rfl,hB,hterm,hx]

/-- Conditioning on the first visit: once initial x is already >=1/2 use
symmetry and monotonicity; otherwise peel the next independent sign. -/
theorem post_hit (r : Bias) (hr : r.val ≤ 0) (n : ℕ) (x : ℝ) (γ : ℕ → ℝ) (hγ : ∀ i,0≤γ i) :
    (1/2)*(iid r n).real (visit x γ n) ≤ (iid r n).real {z | 1/2 ≤ terminal x γ z} := by
  induction n generalizing x γ with
  | zero =>
    by_cases hx : 1/2 ≤ x
    · exact (mul_le_of_le_one_right (by norm_num) ((measureReal_mono (μ:=iid r 0) (subset_univ _)).trans_eq probReal_univ)).trans (favorable_half γ hγ r hr hx 0)
    · have hz : visit x γ 0 = ∅ := by ext z; simp [visit,walk]; simpa only [one_div] using lt_of_not_ge hx
      simp [hz]
  | succ n ih =>
    by_cases hx : 1/2 ≤ x
    · exact (mul_le_of_le_one_right (by norm_num) ((measureReal_mono (μ:=iid r (n+1)) (subset_univ _)).trans_eq probReal_univ)).trans (favorable_half γ hγ r hr hx _)
    rw [cons_sections,cons_sections,← integral_const_mul]
    apply integral_mono Integrable.of_finite Integrable.of_finite
    intro b
    have h1 : {z : Fin n → Bool | Fin.cons b z ∈ visit x γ (n+1)} = visit (clip 1 (x+γ 0*sign b)) (fun j ↦ γ (j+1)) n :=
      ext fun z ↦ visit_cons (lt_of_not_ge hx) γ b z
    have h2 : {z : Fin n → Bool | Fin.cons b z ∈ {w | 1/2 ≤ terminal x γ w}} =
        {z | 1/2 ≤ terminal (clip 1 (x+γ 0*sign b)) (fun j ↦ γ (j+1)) z} := by
      ext z; change _ ≤ walk 1 x γ (readSign (Fin.cons b z)) (n+1) ↔ _; rw [walk_cons _ _ _ _ le_rfl]; rfl
    dsimp only
    rw [h1,h2]
    exact ih _ _ fun j ↦ hγ (j+1)

theorem block_endpoint (r : Bias) (hr : 0≤r.val) (n : ℕ) (x : ℝ) (hx : 0≤x) (γ : ℕ → ℝ) (hγ : ∀ i,0≤γ i)
    (hm : 5 ≤ r.val * ∑ i : Fin n,γ i.val) :
    1/16 ≤ (iid (AffineTesting.flip r) n).real {z | 1/2 ≤ terminal x γ z} := by
  have hh := block_fluctuation r hr _ (fun i ↦ hγ i.val) hm
  have hv := hh.trans (measureReal_mono (fun z hz ↦ weighted_sum_visits hx γ z hz))
  have h := post_hit (AffineTesting.flip r) (by change -r.val≤0; linarith) n x γ hγ
  linarith only [hv,h]

end LastIterate.Schedules
