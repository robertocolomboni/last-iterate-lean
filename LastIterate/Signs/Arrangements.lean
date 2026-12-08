module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-! # Counting faces of a homogeneous real hyperplane arrangement

Keep three genuine signs, including equality. On adding one hyperplane, a
previous face either retains one sign or meets that hyperplane and permits at
most three. The latter faces give distinct faces of the restricted arrangement
in the hyperplane. This is the chamber-splitting recurrence with the boundary
faces retained.
-/
public section
namespace LastIterate.Signs

universe u

open Module
open scoped BigOperators

/-- Negative/zero/positive, encoded by 0/1/2. -/
@[expose] noncomputable def ternarySign (a : ℝ) : Fin 3 :=
  if a < 0 then 0 else if a = 0 then 1 else 2

private lemma sign_pos {x : ℝ} (hx : 0 < x) : ternarySign x = 2 := by
  simp [ternarySign, not_lt_of_gt hx, ne_of_gt hx]

private lemma sign_neg {x : ℝ} (hx : x < 0) : ternarySign x = 0 := by simp [ternarySign, hx]

private lemma sign_zero : ternarySign 0 = 1 := by simp [ternarySign]

private lemma sign_posmix {x y c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (he : ternarySign x = ternarySign y) :
    ternarySign (c*x+d*y) = ternarySign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;>
    rcases lt_trichotomy y 0 with hy | rfl | hy <;>
    simp_all [sign_zero, sign_neg, sign_pos]
  · exact sign_neg (add_neg (mul_neg_of_pos_of_neg hc hx) (mul_neg_of_pos_of_neg hd hy))
  · exact sign_pos (add_pos (mul_pos hc hx) (mul_pos hd hy))

private lemma not_same_sign_crossing {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (T : Fin n → E →ₗ[ℝ] ℝ) (L : E →ₗ[ℝ] ℝ) {x y : E}
    (he : ∀ j, ternarySign (T j x) = ternarySign (T j y))
    (hdiff : ternarySign (L x) ≠ ternarySign (L y)) :
    ∃ w : LinearMap.ker L, ∀ j, ternarySign (T j w) = ternarySign (T j x) := by
  have hmix (u v : E) (hu : L u < 0) (hv : 0 < L v)
      (h : ∀ j, ternarySign (T j u) = ternarySign (T j v)) :
      ∃ w : LinearMap.ker L, ∀ j, ternarySign (T j w) = ternarySign (T j u) := by
    let w := (L v) • u + (-L u) • v
    have hw : L w = 0 := by simp [w, smul_eq_mul]; ring
    refine ⟨⟨w,hw⟩,fun j ↦ ?_⟩
    change ternarySign (T j w) = _
    simp only [w, map_add, map_smul, smul_eq_mul]
    exact sign_posmix hv (neg_pos.mpr hu) (h j)
  rcases lt_trichotomy (L x) 0 with hx | hx | hx
  · rcases lt_trichotomy (L y) 0 with hy | hy | hy
    · simp [ternarySign, hx, hy] at hdiff
    · exact ⟨⟨y,hy⟩,fun j ↦ (he j).symm⟩
    · exact hmix x y hx hy he
  · exact ⟨⟨x,hx⟩,fun _ ↦ rfl⟩
  · rcases lt_trichotomy (L y) 0 with hy | hy | hy
    · obtain ⟨w,hw⟩ := hmix y x hy hx (fun j ↦ (he j).symm)
      exact ⟨w,fun j ↦ (hw j).trans (he j).symm⟩
    · exact ⟨⟨y,hy⟩,fun j ↦ (he j).symm⟩
    · simp [sign_pos hx, sign_pos hy] at hdiff

/-- All realizable sign patterns of n linear forms, including ties. -/
@[expose] noncomputable def facePatterns {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (T : Fin n → E →ₗ[ℝ] ℝ) : Finset (Fin n → Fin 3) := by
  classical
  exact Finset.univ.filter (fun b ↦ ∃ x, ∀ j, ternarySign (T j x) = b j)

@[simp] theorem mem_facePatterns {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {T : Fin n → E →ₗ[ℝ] ℝ} {b : Fin n → Fin 3} :
    b ∈ facePatterns T ↔ ∃ x, ∀ j, ternarySign (T j x) = b j := by simp [facePatterns]

private theorem face_recurrence {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (T : Fin (n+1) → E →ₗ[ℝ] ℝ) :
    (facePatterns T).card ≤ (facePatterns (fun j ↦ T j.succ)).card +
      2 * (facePatterns (fun j ↦ (T j.succ).comp (LinearMap.ker (T 0)).subtype)).card := by
  classical
  let D := facePatterns (fun j : Fin n ↦ T j.succ)
  let K := facePatterns (fun j : Fin n ↦ (T j.succ).comp (LinearMap.ker (T 0)).subtype)
  let R (b : Fin (n+1) → Fin 3) (j : Fin n) := b j.succ
  let F (c : Fin n → Fin 3) := (facePatterns T).filter (fun b ↦ R b = c)
  have hR : Set.MapsTo R (facePatterns T) D := by
    intro b hb
    obtain ⟨x,hx⟩ := mem_facePatterns.mp hb
    exact mem_facePatterns.mpr ⟨x,fun j ↦ hx j.succ⟩
  have hK : K ⊆ D := by
    intro c hc
    obtain ⟨x,hx⟩ := mem_facePatterns.mp hc
    exact mem_facePatterns.mpr ⟨x,fun j ↦ hx j⟩
  have same (c) (b b' : Fin (n+1) → Fin 3) (h : R b = c) (h' : R b' = c)
      (hz : b 0 = b' 0) : b = b' := by
    funext i
    refine Fin.cases hz (fun j ↦ ?_) i
    exact congrFun (h.trans h'.symm) j
  have hfiber (c : Fin n → Fin 3) :
      (F c).card ≤ 1 + (if c ∈ K then 2 else 0) := by
    by_cases hc : c ∈ K
    · simp only [hc, ite_true]
      have hbound := Finset.card_le_card_of_injOn (s := F c) (t := Finset.univ)
        (fun b ↦ b 0) (fun _ _ ↦ Finset.mem_univ _) (fun b h b' h' h0 ↦
          same c b b' (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp h').2 h0)
      simpa using hbound
    · simp only [hc, ite_false, add_zero]
      apply Finset.card_le_one_iff.mpr
      intro b b' hb hb'
      obtain ⟨hb,hr⟩ := Finset.mem_filter.mp hb
      obtain ⟨hb',hr'⟩ := Finset.mem_filter.mp hb'
      apply same c b b' hr hr'
      by_contra hne
      obtain ⟨x,hx⟩ := mem_facePatterns.mp hb
      obtain ⟨y,hy⟩ := mem_facePatterns.mp hb'
      have hx' (j : Fin n) : ternarySign (T j.succ x) = c j := (hx j.succ).trans (congrFun hr j)
      have hy' (j : Fin n) : ternarySign (T j.succ y) = c j := (hy j.succ).trans (congrFun hr' j)
      obtain ⟨w,hw⟩ := not_same_sign_crossing (fun j : Fin n ↦ T j.succ) (T 0)
        (fun j ↦ (hx' j).trans (hy' j).symm)
        (show ternarySign (T 0 x) ≠ ternarySign (T 0 y) by rwa [hx 0, hy 0])
      exact hc (mem_facePatterns.mpr ⟨w,fun j ↦ (hw j).trans (hx' j)⟩)
  calc
    _ = ∑ c ∈ D, (F c).card := Finset.card_eq_sum_card_fiberwise hR
    _ ≤ ∑ c ∈ D, (1 + if c ∈ K then 2 else 0) := Finset.sum_le_sum (fun c _ ↦ hfiber c)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simpa [D, K, Nat.mul_comm] using
        congrArg (fun s : Finset (Fin n → Fin 3) ↦ D.card + s.card*2)
          (show D.filter (· ∈ K) = K by ext c; simp [and_iff_right_of_imp (fun h ↦ hK h)])

/-- Weighted face count, with the factor two recording the two strict sides
of a hyperplane through an existing face. -/
@[expose] def faceCapacity (n q : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (q+1), 2^j * n.choose j

private lemma faceCapacity_step (n q : ℕ) :
    faceCapacity (n+1) (q+1) = faceCapacity n (q+1) + 2*faceCapacity n q := by
  unfold faceCapacity
  rw [Finset.sum_range_succ' (n := q+1) (f := fun j ↦ 2^j*(n+1).choose j)]
  simp only [Nat.choose_succ_succ, Nat.choose_zero_right, pow_zero, mul_one]
  simp_rw [Nat.mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (n := q+1) (f := fun j ↦ 2^j*n.choose j)]
  simp only [Nat.choose_zero_right, pow_zero, mul_one]
  rw [Finset.mul_sum]
  have ht (j : ℕ) : 2^(j+1)*n.choose j = 2*(2^j*n.choose j) := by ring
  simp_rw [ht, Nat.succ_eq_add_one]
  omega

private lemma faceCapacity_mono_rows (n q : ℕ) : faceCapacity n q ≤ faceCapacity (n+1) q :=
  Finset.sum_le_sum (fun j _ ↦ Nat.mul_le_mul_left _ (Nat.choose_le_choose j (Nat.le_succ n)))

private lemma face_card_le_succ_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (T : Fin (n+1) → E →ₗ[ℝ] ℝ) (h0 : T 0 = 0) :
    (facePatterns T).card ≤ (facePatterns (fun j ↦ T j.succ)).card := by
  apply Finset.card_le_card_of_injOn (fun b (j : Fin n) ↦ b j.succ)
  · intro b hb
    obtain ⟨x,hx⟩ := mem_facePatterns.mp hb
    exact mem_facePatterns.mpr ⟨x,fun j ↦ hx j.succ⟩
  · intro a ha b hb hab
    obtain ⟨x,hx⟩ := mem_facePatterns.mp ha
    obtain ⟨y,hy⟩ := mem_facePatterns.mp hb
    have hz : a 0 = b 0 := by rw [← hx 0, ← hy 0, h0]; rfl
    exact funext (Fin.cases hz (fun j ↦ congrFun hab j))

/-- Face count with ties for an arbitrary arrangement. Proven by restriction
to the newly inserted hyperplane and the dimension drop for its kernel. -/
theorem facePatterns_card_le (n : ℕ) {E : Type u} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (T : Fin n → E →ₗ[ℝ] ℝ) :
    (facePatterns T).card ≤ faceCapacity n (finrank ℝ E) := by
  induction n generalizing E with
  | zero =>
    apply (Finset.card_le_univ _).trans
    simp only [Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty]
    unfold faceCapacity
    rw [Finset.sum_range_succ']
    simp
  | succ n ih =>
    by_cases h0 : T 0 = 0
    · exact (face_card_le_succ_zero T h0).trans ((ih _).trans (faceCapacity_mono_rows ..))
    · have hr := Module.Dual.finrank_ker_add_one_of_ne_zero h0
      obtain ⟨d,hd⟩ : ∃ d, finrank ℝ E = d+1 := ⟨_, hr.symm⟩
      rw [hd, faceCapacity_step]
      apply (face_recurrence T).trans
      apply Nat.add_le_add
      · simpa [← hd] using ih (fun j : Fin n ↦ T j.succ)
      · apply Nat.mul_le_mul_left
        have he : finrank ℝ (LinearMap.ker (T 0)) = d := by omega
        simpa only [he] using ih (fun j : Fin n ↦ (T j.succ).comp (LinearMap.ker (T 0)).subtype)

/-- Growth bound normalised by n/q. In contrast to an n^q bound this can be
absorbed by exp(-c n) already at n proportional to q. -/
theorem faceCapacity_le_ratio_pow {q n : ℕ} (hq : 0 < q) (hqn : q ≤ n) :
    (faceCapacity n q : ℝ) ≤ (Real.exp 2 * n / q)^q := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast (hq.trans_le hqn)
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  let u := (q : ℝ)/n
  have hu : 0 < u := div_pos hqr hnr
  have hu1 : u ≤ 1 := (div_le_one hnr).mpr (by exact_mod_cast hqn)
  have hsum : (faceCapacity n q : ℝ) * u^q ≤ (2*u+1)^n := by
    simp only [faceCapacity, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_mul]
    rw [add_pow]
    simp only [one_pow, mul_one]
    calc
      _ ≤ ∑ j ∈ Finset.range (q+1), (2*u)^j * (n.choose j : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_pow, mul_right_comm (2^j) (n.choose j : ℝ)]
        have h := pow_le_pow_of_le_one hu.le hu1 (by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp hj : j ≤ q)
        gcongr
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
        (fun _ _ _ ↦ by positivity)
  have hexp : (2*u+1)^n ≤ (Real.exp 2)^q := by
    calc
      _ ≤ (Real.exp (2*u))^n := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
      _ = (Real.exp 2)^q := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        dsimp [u]
        field_simp
  have he : Real.exp 2 * (n : ℝ) / q = Real.exp 2 / u := by dsimp [u]; field_simp
  rw [he, div_pow]
  exact (le_div_iff₀ (pow_pos hu q)).mpr (hsum.trans hexp)

end LastIterate.Signs
