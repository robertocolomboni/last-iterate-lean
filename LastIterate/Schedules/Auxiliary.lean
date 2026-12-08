module
public import LastIterate.Schedules.Conditioning
public import LastIterate.Schedules.Selection
import all LastIterate.Schedules.Coupling
import all LastIterate.Schedules.Walk

/-! Phase-by-phase conditional sign law. On a selected seed, the auxiliary
law has terminal P(W_n≥1/4)≥1/64 (4279–4298). -/
public section
namespace LastIterate.Schedules
open Set MeasureTheory AffineTesting
open scoped BigOperators

theorem split_sections {m n : ℕ} (r : Fin (m+n) → Bias) (E : Set (Fin (m+n) → Bool)) :
    (productLaw r).real E = ∫ u, (productLaw (fun i ↦ r (i.natAdd m))).real {v | Fin.append u v ∈ E}
      ∂productLaw (fun i ↦ r (i.castAdd n)) := by
  rw [← preimage_real (append_map r) (Set.to_countable E).measurableSet]
  exact product_sections _ _ _ (Set.to_countable _).measurableSet

theorem phases (r : Bias) (hr : 0≤r.val) (m n : ℕ) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (γ : ℕ → ℝ) (hγ : ∀ i,0≤γ i) (hm : 5≤r.val*∑ i : Fin m,γ i.val)
    (ht : r.val*(∑ i : Fin n,γ (m+i.val))≤1/16) :
    1/64 ≤ (productLaw (Fin.append (fun _ : Fin m ↦ AffineTesting.flip r) (fun _ : Fin n ↦ r))).real
      {z | 1/4 ≤ terminal x γ z} := by
  classical
  let P := iid (AffineTesting.flip r) m
  let E := {u : Fin m → Bool | 1/2 ≤ terminal x γ u}
  have he := block_endpoint r hr m x hx.1 γ hγ hm
  change 1/16 ≤ P.real E at he
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  let C (u : Fin m → Bool) := (iid r n).real {v | 1/4 ≤ terminal (terminal x γ u) (fun i ↦ γ (m+i)) v}
  have h (u) : E.indicator (fun _ ↦ (1/4:ℝ)) u ≤ C u := by
    by_cases hu : u ∈ E
    · rw [indicator_of_mem hu]
      exact (tail_finish r hr _ (fun i ↦ hγ _) (walk_mem hx γ (readSign u) m) hu ht).2
    · rw [indicator_of_notMem hu]; exact measureReal_nonneg
  have hh := integral_mono (μ:=P) Integrable.of_finite Integrable.of_finite h
  rw [integral_indicator_const _ hE,smul_eq_mul] at hh
  rw [split_sections]
  simp only [Fin.append_left,Fin.append_right]
  change _ ≤ ∫ u, (iid r n).real {v | 1/4 ≤ terminal x γ (Fin.append u v)} ∂P
  simp only [terminal_append]
  exact (show 1/64 ≤ P.real E*(1/4:ℝ) by linarith only [he]).trans hh

noncomputable abbrev blockBias (r : Bias) (a b i : ℕ) := if a ≤ i ∧ i < b then AffineTesting.flip r else r

theorem conditional_aux (r : Bias) (hr : 0≤r.val) {a b n : ℕ} (hab : a≤b) (hbn : b≤n)
    (x : ℝ) (hx : x∈Icc (0:ℝ) 1) (γ : ℕ → ℝ) (hγ : ∀ i,0≤γ i)
    (hm : 5 ≤ r.val*∑ i ∈ Finset.Ico a b,γ i) (ht : r.val*tail γ n b≤1/16) :
    1/64 ≤ (productLaw (fun i : Fin n ↦ blockBias r a b i.val)).real {z | 1/4 ≤ terminal x γ z} := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hbn
  rw [Nat.add_assoc] at ht ⊢
  rw [split_sections (m:=a) (n:=m+k)]
  have hb : (fun i : Fin (m+k) ↦ blockBias r a (a+m) (i.natAdd a).val) =
      Fin.append (fun _ : Fin m ↦ AffineTesting.flip r) (fun _ : Fin k ↦ r) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left]; simp [blockBias,j.isLt]
    · rw [Fin.append_right]; simp [blockBias]
  have hpre : (fun i : Fin a ↦ blockBias r a (a+m) (i.castAdd (m+k)).val) = fun _ ↦ r := by
    funext i; simp [blockBias,not_le.mpr i.isLt]
  rw [hb,hpre]
  change _ ≤ ∫ u, (productLaw _).real {v | 1/4 ≤ terminal x γ (Fin.append u v)} ∂iid r a
  simp only [terminal_append]
  have hm' : 5 ≤ r.val*∑ i : Fin m,γ (a+i.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ γ (a+j))]
    rw [Finset.sum_Ico_eq_sum_range] at hm
    simpa using hm
  have ht' : r.val*(∑ i : Fin k,γ (a+(m+i.val)))≤1/16 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ γ (a+(m+j)))]; unfold tail at ht
    rw [Finset.sum_Ico_eq_sum_range] at ht
    simpa [← Nat.add_assoc] using ht
  have hh (u : Fin a → Bool) := phases r hr m k (terminal x γ u) (walk_mem hx γ (readSign u) a)
    (fun i ↦ γ (a+i)) (fun _ ↦ hγ _) hm' ht'
  exact (le_of_eq (by simp : 1/64 = ∫ _u : Fin a → Bool, (1/64:ℝ) ∂iid r a)).trans
    (integral_mono Integrable.of_finite Integrable.of_finite hh)

end LastIterate.Schedules
