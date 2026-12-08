module
public import LastIterate.Regression.Noise
public import LastIterate.Regression.Slow
public import LastIterate.Regression.FiniteRun

/-! The exact two worst-case comparisons in Proposition squared-last.
The tuned assertion is an infimum over every strictly positive step,
after taking the supremum over laws for each method and each step. -/
@[expose] public section
namespace LastIterate.Regression
open Set Real
noncomputable def rate (n : ℕ) (η : ℝ) := min 1 (1/(n*η))+min 1 η
noncomputable def tuned (m : Method) (n : ℕ) := ⨅ η : {v : ℝ // 0<v}, worst m η n

theorem tuned_rate {n : ℕ} (hn : 0<n) :
    0<1/sqrt (n:ℝ) ∧ (∀ η : ℝ,0<η → 1/sqrt (n:ℝ) ≤ rate n η) ∧
      rate n (1/sqrt (n:ℝ))=2/sqrt (n:ℝ) := by
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hS := sq_sqrt (show (0:ℝ)≤n by positivity)
  have hp : 0<sqrt (n:ℝ) := by positivity
  have hs : 1≤sqrt (n:ℝ) := (one_le_sqrt.mpr hn₁)
  have h₁ : 1/sqrt (n:ℝ)≤1 := (div_le_iff₀ hp).mpr (by linarith)
  have hid : 1/((n:ℝ)*(1/sqrt n))=1/sqrt n := by
    field_simp [hp.ne',show (n:ℝ)≠0 by positivity]; linarith
  refine ⟨by positivity,?_,?_⟩
  · intro η hη
    by_cases h : η≤1/sqrt (n:ℝ)
    · have ht : 1/sqrt (n:ℝ)≤1/((n:ℝ)*η) := by
        rw [← hid]; exact one_div_le_one_div_of_le (by positivity) (by gcongr)
      exact (le_min h₁ ht).trans (le_add_of_nonneg_right (le_min (by norm_num) hη.le))
    · exact (le_min h₁ (le_of_not_ge h)).trans (le_add_of_nonneg_left (le_min (by norm_num) (by positivity)))
  · rw [rate,hid,min_eq_right h₁]; ring

/-- Sharp fixed-step risk, and the result after tuning, with simultaneous
positive numerical comparison constants for both methods. -/
theorem squared_last :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ (m : Method) (n : ℕ),0<n →
      (∀ η : ℝ,0<η → c*rate n η ≤ worst m η n ∧ worst m η n ≤ C*rate n η) ∧
      c/sqrt (n:ℝ) ≤ tuned m n ∧ tuned m n ≤ C/sqrt (n:ℝ) := by
  obtain ⟨K,hK,hu⟩ := upper_raw
  let U := max 2 K
  have hU₂ : 2≤U := le_max_left .. 
  have hUK : K≤U := le_max_right ..
  have hU : 0≤U := by linarith
  let c : ℝ := 1/32
  have hc : 0<c := by norm_num [c]
  refine ⟨c,2*U,hc,by linarith,?_⟩; intro m n hn
  have hfixed (η : ℝ) (hη : 0<η) :
      c*rate n η ≤ worst m η n ∧ worst m η n ≤ U*rate n η := by
    have ha : 0≤1/((n:ℝ)*η) := by positivity
    have hb : 0≤min 1 η := le_min (by norm_num) hη.le
    have hab : 0≤min 1 (1/((n:ℝ)*η)) := le_min (by norm_num) ha
    refine ⟨?_,?_⟩
    · dsimp only [c,rate]
      linarith only [slow_witness m hη hn,noise_witness m hη n,hb]
    · by_cases h₁ : 1/((n:ℝ)*η) ≤ 1
      · by_cases h₂ : η≤1
        · rw [rate,min_eq_right h₁,min_eq_right h₂]
          exact (hu m η hη n hn).trans (mul_le_mul_of_nonneg_right hUK (by linarith))
        · rw [rate,min_eq_left (le_of_not_ge h₂)]
          exact (upper_cap m η n).trans (by nlinarith only [hU₂,mul_nonneg hU hab])
      · rw [rate,min_eq_left (le_of_not_ge h₁)]
        exact (upper_cap m η n).trans (by nlinarith only [hU₂,mul_nonneg hU hb])
  obtain ⟨hs,hl,ht⟩ := tuned_rate hn
  have hnrate (η : ℝ) (hη : 0<η) : 0≤rate n η := by
    exact hs.le.trans (hl η hη)
  refine ⟨fun η hη ↦ ⟨(hfixed η hη).1,(hfixed η hη).2.trans (mul_le_mul_of_nonneg_right (by linarith) (hnrate η hη))⟩,?_,?_⟩
  · have : Nonempty {v : ℝ // 0<v} := ⟨⟨1,by norm_num⟩⟩
    apply le_ciInf; intro η
    rw [← mul_one_div]
    exact (mul_le_mul_of_nonneg_left (hl η η.2) hc.le).trans (hfixed η η.2).1
  · let η : {v : ℝ // 0<v} := ⟨1/sqrt (n:ℝ),hs⟩
    have hbd : BddBelow (range (fun t : {v : ℝ // 0<v} ↦ worst m t n)) :=
      ⟨0,fun _ ⟨t,he⟩ ↦ he ▸ (mul_nonneg hc.le (hnrate t t.2)).trans (hfixed t t.2).1⟩
    refine (ciInf_le hbd η).trans ((hfixed η η.2).2.trans_eq ?_)
    change U*rate n (1/sqrt (n:ℝ))=_
    rw [ht]; ring

end LastIterate.Regression
