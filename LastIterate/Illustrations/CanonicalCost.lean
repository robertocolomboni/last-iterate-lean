module
public import LastIterate.Lower.SharpMain
public import LastIterate.Lower.MinimaxUpper
import all LastIterate.Lower.WorstCase

/-! Cost of insisting on the expectation-tuned SGD step as confidence varies. -/
public section
namespace LastIterate.Illustrations
open Real WorstCase
theorem canonical_cost {d n : ℕ} {D G δ : ℝ} (hd : 0<d) (hn : 0<n)
    (hD : 0<D) (hG : 0<G) (hδ : 0<δ) (hδ' : δ≤1/8)
    (A : Learner d n D G (D/(G*sqrt n)))
    (hA : Admissible (D:=D) (G:=G) (η:=D/(G*sqrt n)) hn A) :
    (1/40:ℝ)*(D*G/sqrt n)*min (n:ℝ) (log (exp 1/δ))≤
      worstQuant (D:=D) (G:=G) (η:=D/(G*sqrt n)) A δ := by
  obtain ⟨_,_,h⟩ := sharp hd
  have hs := sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ)<n)
  have hη := div_pos hD (mul_pos hG hs)
  have hp := ((h hn hD hG hη A hA).2 δ hδ hδ').1
  have hm : 0≤min (D*G) (D^2/(n*(D/(G*sqrt n)))) := le_min (by positivity) (by positivity)
  have he : D/(G*sqrt n)*G^2=D*G/sqrt n := by field_simp
  rw [quantRate,he] at hp
  linarith only [hp,hm]

/-- Exact ratio to the minimax rate function in the unsaturated regime; constants in
the actual minimax comparison remain those of the separate minimax theorem. -/
theorem canonical_ratio {D G t N : ℝ} (hN : 0<N) (ht : 0≤t) (htN : t≤N) :
    D*G/sqrt N*min N t=sqrt t*(D*G*sqrt (min 1 (t/N))) := by
  rw [min_eq_right htN,min_eq_right ((div_le_one hN).mpr htN),sqrt_div ht]
  field_simp [ne_of_gt (sqrt_pos.mpr hN)]
  linear_combination D*G*(mul_self_sqrt ht).symm
open AffineMinimax
/-- Comparison to the genuine unrestricted minimax quantile on the common public
instance class, not merely comparison between two formal rate expressions. -/
theorem canonical_vs_minimax {d n : ℕ} {D G δ : ℝ} (hd : 0<d) (hn : 0<n)
    (hD : 0<D) (hG : 0<G) (hδ : 0<δ) (hδ' : δ≤1/8)
    (hl : log (exp 1/δ)≤n) (A : Learner d n D G (D/(G*sqrt n)))
    (hA : Admissible (D:=D) (G:=G) (η:=D/(G*sqrt n)) hn A) :
    let t := log (exp 1/δ)
    let c := D*G/sqrt n*t
    (1/40:ℝ)*c≤worstQuant (D:=D) (G:=G) (η:=D/(G*sqrt n)) A δ ∧
    (⨅ B : FullLearner d n D G,worstQuantile (D:=D) (G:=G) B δ)≤ENNReal.ofReal (36*(c/sqrt t)) := by
  intro t c
  have ht : 0<t := log_pos ((lt_div_iff₀ hδ).mpr (by linarith only [hδ',add_one_le_exp (1:ℝ)]))
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hcan := canonical_cost hd hn hD hG hδ hδ' A hA
  rw [min_eq_right hl,mul_assoc] at hcan
  refine ⟨hcan,?_⟩
  have hmin := (MinimaxUpper.minimax_all hd hn hD hG hδ hδ').2.2.2
  have hroot : sqrt (t/n)≤1 := (sqrt_le_iff).mpr ⟨zero_le_one,by simpa using (div_le_one hn').mpr hl⟩
  have hratio := canonical_ratio (D:=D) (G:=G) hn' ht.le hl
  rw [min_eq_right hl,min_eq_right ((div_le_one hn').mpr hl)] at hratio
  have he : c/sqrt t=D*G*sqrt (t/n) := (div_eq_iff (sqrt_pos.mpr ht).ne').mpr (by
    change D*G/sqrt n*t=_
    rw [hratio,mul_comm])
  rwa [he,←min_eq_right hroot] 

end LastIterate.Illustrations
