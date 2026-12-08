module
public import LastIterate.Lower.SharpUpper
import all LastIterate.Lower.WorstCase
public import LastIterate.Refinement.ExpectedPairs

/-! At a fixed dimension, both rate comparisons require the small-step
cap, and the quantile also requires a separate extreme-confidence cap. -/
@[expose] public section
namespace LastIterate.WorstCase
open Set MeasureTheory Real
def FixedSharp (d : ℕ) (a b : ℝ) : Prop :=
  ∀ {n : ℕ} {D G η : ℝ} (hn : 0<n) (_ : 0<D) (_ : 0<G) (_ : 0<η)
    (A : Learner d n D G η) (_ : Admissible (D:=D) (G:=G) (η:=η) hn A),
    (a*meanRate n D G η ≤ worstMean (D:=D) (G:=G) (η:=η) A ∧
     worstMean (D:=D) (G:=G) (η:=η) A ≤ b*meanRate n D G η) ∧
    ∀ δ : ℝ,0<δ → δ≤1/8 →
    a*quantRate n D G η δ ≤ worstQuant (D:=D) (G:=G) (η:=η) A δ ∧
     worstQuant (D:=D) (G:=G) (η:=η) A δ ≤ b*quantRate n D G η δ

theorem sharp_fixed_of_mean {d : ℕ} (hd : 0<d) {C : ℝ} (hm : FixedMean d C) :
    ∃ K : ℝ,0<K ∧ FixedSharp d (1/40) K := by
  obtain ⟨Kp,hKp,hp⟩ := last_iterate_confidence.{0,0}
  obtain ⟨P,hP,hpac⟩ := fixed_confidence hKp hp hd
  let K := max 2 (max C P)
  have hK₂ : 2≤K := le_max_left .. 
  have hKC : C≤K := (le_max_left ..).trans (le_max_right ..)
  have hKP : P≤K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,by linarith,?_⟩; intro n D G η hn hD hG hη A hA
  obtain ⟨e,he⟩ := SmallStep.euclidean_direction hd
  let I₀ := coinInstance e he D G hD.le hG.le
  let a := D^2/(n*η)
  let b := η*G^2
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b];positivity
  have hDG := mul_nonneg hD.le hG.le
  have hmin := le_min hDG ha
  have hside : D*G≤a ↔ (n:ℝ)*η*G≤D := by
    dsimp only [a]
    rw [show D^2/(n*η) = D*(D/(n*η)) by ring]
    rw [mul_le_mul_iff_right₀ hD,le_div_iff₀ (show 0<(n:ℝ)*η by positivity),mul_comm G]
  have hsmall (hs : (n:ℝ)*η*G≤D) : D*G+n*η*G^2≤2*(D*G) := by
    nlinarith only [mul_le_mul_of_nonneg_right hs hG.le]
  have hlarge (hs : D≤(n:ℝ)*η*G) : D*G+n*η*G^2≤2*(b*n) := by
    dsimp [b]; nlinarith only [mul_le_mul_of_nonneg_right hs hG.le]
  have hmeanlo := (sharp_small (δ:=1/8) hd hn hD hG hη (by norm_num) le_rfl hA).1
  refine ⟨⟨?_,?_⟩,?_⟩
  · change (1/40)*(min (D*G) a+b)≤_
    change (min (D*G) a+b)/16≤_ at hmeanlo
    linarith only [hmeanlo,hmin,hb]
  · apply csSup_le (range_nonempty_iff_nonempty.mpr ⟨I₀⟩)
    rintro _ ⟨I,rfl⟩
    change _ ≤ K*(min (D*G) a+b)
    by_cases hs : (n:ℝ)*η*G≤D
    · rw [min_eq_left (hside.mpr hs)]
      apply (mean_cap hA hη.le hG.le I).trans
      nlinarith only [hsmall hs,mul_le_mul_of_nonneg_right hK₂ hDG,mul_nonneg (by linarith : 0≤K) hb]
    · rw [min_eq_right (le_of_not_ge (fun hh ↦ hs (hside.mp hh)))]
      exact (hm hn A hD hG hη hA I).trans (mul_le_mul_of_nonneg_right hKC (add_nonneg ha hb))
  · intro δ hδ hδ'
    have hδ₁ : δ<1 := by linarith
    let t := log (exp 1/δ)
    have ht : 1≤t := log_delta hδ hδ₁
    have hr : 0≤min (n:ℝ) t := le_min (by positivity) (by linarith)
    refine ⟨?_,?_⟩
    · have h := (sharp_small hd hn hD hG hη hδ hδ' hA).2
      dsimp [quantRate]; linarith only [h]
    · apply csSup_le (range_nonempty_iff_nonempty.mpr ⟨I₀⟩)
      rintro _ ⟨I,rfl⟩
      change _ ≤ K*(min (D*G) a+b*min (n:ℝ) t)
      by_cases hs : (n:ℝ)*η*G≤D
      · rw [min_eq_left (hside.mpr hs)]
        apply (quant_cap hA hη.le hG.le hD.le hδ.le I).trans
        nlinarith only [hsmall hs,mul_le_mul_of_nonneg_right hK₂ hDG,mul_nonneg (by linarith : 0≤K) (mul_nonneg hb hr)]
      · rw [min_eq_right (le_of_not_ge (fun hh ↦ hs (hside.mp hh)))]
        by_cases ht' : t≤n
        · rw [min_eq_right ht']
          exact (hpac hn A hD hG hη hA hδ hδ₁ I).trans (mul_le_mul_of_nonneg_right hKP (add_nonneg ha (mul_nonneg hb (by linarith))))
        · rw [min_eq_left (le_of_not_ge ht')]
          apply (quant_cap hA hη.le hG.le hD.le hδ.le I).trans
          nlinarith only [hlarge (le_of_not_ge hs),
            mul_le_mul_of_nonneg_right hK₂ (mul_nonneg hb (Nat.cast_nonneg n)),mul_nonneg (by linarith : 0≤K) ha]

theorem sharp_from_expected {K : ℝ} (hK : 0<K) (he : InitialExpected.{0,0} K) :
    ∀ d : ℕ,0<d → ∃ C : ℝ,0<C ∧ FixedSharp d (1/40) C := by
  intro d hd
  obtain ⟨C,_,h⟩ := fixed_mean_of_expected hK he hd
  exact sharp_fixed_of_mean hd h

end LastIterate.WorstCase
