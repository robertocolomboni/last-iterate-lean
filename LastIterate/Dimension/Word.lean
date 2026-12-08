module
public import LastIterate.Dimension.Phases
public import LastIterate.Dimension.Polyhedral

/-! The full, finite word of labeled slopes; its run, cost and phase
invariants. The terminal observation is after all m_k updates. -/
public section
namespace LastIterate.Dimension
open Set Real
open scoped BigOperators InnerProductSpace
noncomputable section
variable {k : ℕ}

@[expose] def plane : Option (Index k) → CoreSpace k := fun i ↦ i.elim 0 direction
@[expose] def value (x : CoreSpace k) := poly plane (fun _ ↦ 0) x
theorem value_le (x : CoreSpace k) {r : ℝ} (hz : 0≤r) (hi : ∀ j,⟪direction j,x⟫_ℝ≤r) :
    value x≤r := poly_le _ _ _ (fun j ↦ by cases j with
      | none => simpa [score,plane] using hz
      | some j => simpa [score,plane] using hi j)
theorem value_nonneg (x : CoreSpace k) : 0≤value x := by simpa [score,plane,value] using score_le (plane (k := k)) (fun _ ↦ 0) none x
theorem value_lower (i : Index k) (x : CoreSpace k) : ⟪direction i,x⟫_ℝ≤value x := by
  simpa [score,plane,value] using score_le (plane (k := k)) (fun _ ↦ 0) (some i) x
theorem value_zero : value (0 : CoreSpace k)=0 := (value_le _ le_rfl (by simp)).antisymm (value_nonneg _)
theorem value_smul {t : ℝ} (ht : 0≤t) (x : CoreSpace k) : value (t • x)=t*value x := by
  apply le_antisymm (value_le _ (mul_nonneg ht (value_nonneg x)) (fun i ↦ by
    rw [real_inner_smul_right]; exact mul_le_mul_of_nonneg_left (value_lower i x) ht))
  obtain ⟨i,hi⟩ := poly_attained plane (fun _ ↦ 0) x
  change value x=score plane (fun _ ↦ 0) i x at hi
  rw [hi]
  cases i with
  | none => simpa [score,plane] using value_nonneg (t • x)
  | some i =>
    simpa only [score,plane,Option.elim_some,add_zero,real_inner_smul_right] using value_lower i (t • x)

@[expose] def finish (x : CoreSpace k) : List (Index k) → CoreSpace k
  | [] => x
  | i::p => finish (x-direction i) p

@[expose] def supported (x : CoreSpace k) : List (Index k) → Prop
  | [] => True
  | i::p => value x=⟪direction i,x⟫_ℝ ∧ supported (x-direction i) p

theorem finish_append (x : CoreSpace k) (p q : List (Index k)) : finish x (p++q)=finish (finish x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih => exact ih _

theorem supported_append (x : CoreSpace k) (p q : List (Index k)) :
    supported x (p++q) ↔ supported x p ∧ supported (finish x p) q := by
  induction p generalizing x with
  | nil => simp [supported,finish]
  | cons i p ih => simp only [List.cons_append,supported,ih,finish,and_assoc]

@[expose] def pairs (j : Fin k) : ℕ → List (Index k)
  | 0 => []
  | r+1 => pairs j r ++ [Sum.inl j,Sum.inr j]
theorem pairs_length (j : Fin k) (r : ℕ) : (pairs j r).length=2*r := by
  induction r with | zero => rfl | succ r ih => simp [pairs,ih]; omega
theorem pairs_finish (x : CoreSpace k) (j : Fin k) (r : ℕ) : finish x (pairs j r)=paired x j r := by
  induction r with
  | zero => simp [pairs,finish,paired]
  | succ r ih =>
    rw [pairs,finish_append,ih]
    exact half_step x j r
theorem pairs_supported (j : Fin k) {x : CoreSpace k} (hx : PhaseInput j x) (r : ℕ) (hr : r≤repeats j) :
    supported x (pairs j r) := by
  induction r with
  | zero => trivial
  | succ r ih =>
    obtain ⟨ha,h₀,hb,h₁⟩ := phase_active j hx (show r<repeats j by omega)
    rw [pairs,supported_append,pairs_finish]
    exact ⟨ih (by omega),(value_le _ h₀ ha).antisymm (value_lower (.inl j) _),
      (value_le _ h₁ hb).antisymm (value_lower (.inr j) _),trivial⟩

@[expose] def historyWord (k : ℕ) : ℕ → List (Index k)
  | 0 => []
  | t+1 => if h : t<k then historyWord k t ++ pairs ⟨t,h⟩ (repeats ⟨t,h⟩) else historyWord k t
@[expose] def word (k : ℕ) := historyWord k k
@[expose] def phaseStart (k q : ℕ) : CoreSpace k := finish 0 (historyWord k q)

theorem phaseAdvance {q : ℕ} (hq : q<k) : phaseStart k (q+1)=
    paired (phaseStart k q) ⟨q,hq⟩ (repeats ⟨q,hq⟩) := by
  simp only [phaseStart,historyWord,dite_eq_left hq,finish_append,pairs_finish]

theorem checkpoints {q : ℕ} (hq : q≤k) :
    (∀ i : Fin k,⟪a i,phaseStart k q⟫_ℝ≤q/4 ∧ ⟪b i,phaseStart k q⟫_ℝ≤q/4) ∧
    (∀ i : Fin k,q ≤ i.val → ⟪a i,phaseStart k q⟫_ℝ=q/4 ∧ ⟪b i,phaseStart k q⟫_ℝ=q/4) ∧
    value (phaseStart k q)=q/4 ∧ supported 0 (historyWord k q) := by
  induction q with
  | zero => simp [phaseStart,historyWord,finish,supported,value_zero]
  | succ t ih =>
    let j : Fin k := ⟨t,by omega⟩
    obtain ⟨hu,he,_,hs⟩ := ih (by omega)
    have hi : PhaseInput j (phaseStart k t) := ⟨fun i ↦ (hu i).1,fun i ↦ (hu i).2,
      fun i h ↦ (he i h).1,fun i h ↦ (he i h).2⟩
    have htrans := phaseAdvance j.isLt
    change phaseStart k (t+1)=paired (phaseStart k t) j (repeats j) at htrans
    rw [htrans]
    have hval : (j.val:ℝ)/4+(repeats j:ℝ)*eps j=((t+1:ℕ):ℝ)/4 := by rw [repeats_eps,Nat.cast_add_one]; dsimp [j]; ring
    have ha := fun i ↦ paired_a j hi (repeats j) i
    have hb := fun i ↦ paired_b j hi (repeats j) i
    simp only [hval] at ha hb
    refine ⟨fun i ↦ ⟨(ha i).1,(hb i).1⟩,fun i h ↦ ⟨(ha i).2 (by change t ≤ i.val; omega),
      (hb i).2 (by change t < i.val; omega)⟩,?_,?_⟩
    · refine (value_le _ (by positivity) (fun i ↦ ?_)).antisymm ?_
      · cases i with | inl i => exact (ha i).1 | inr i => exact (hb i).1
      · exact ((ha j).2 le_rfl).symm.le.trans (value_lower (.inl j) _)
    · simp only [historyWord,dite_eq_left (show t<k by omega),supported_append]
      exact ⟨hs,pairs_supported j hi _ le_rfl⟩

theorem word_supported (k : ℕ) : supported 0 (word k) := (checkpoints (k := k) le_rfl).2.2.2
theorem word_value (k : ℕ) : value (finish 0 (word k))=k/4 := (checkpoints (k := k) le_rfl).2.2.1

/-- See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
theorem external_path (k : ℕ) :
    LinearIndependent ℝ (direction (k := k)) ∧ (∀ j : Index k,‖direction j‖≤1) ∧
    (∀ i j : Fin k, ⟪a i,a j⟫_ℝ=(if i=j then 1-3*eps i else 0) ∧
      ⟪a i,b j⟫_ℝ=(if i<j then 0 else if i=j then -(1-2*eps i) else -eps j) ∧
      ⟪b i,b j⟫_ℝ=(if i=j then 1 else -eps (min i j))) ∧
    supported 0 (word k) ∧ value (finish 0 (word k))=k/4 :=
  ⟨dir_indep,directions_unit,fun i j ↦ ⟨aa i j,ab i j,bb i j⟩,word_supported k,word_value k⟩

end
end LastIterate.Dimension
