module
public import LastIterate.Applications.ClassicalTuning
public import LastIterate.Applications.PublicProjected
public import LastIterate.Lower.FixedMoment
public import LastIterate.Lower.SharpMain
public import LastIterate.MainModels
import all LastIterate.Lower.AffineMinimax
import all LastIterate.Lower.WorstCase

/-! All clauses of the two-method corollary. Public input includes neither
the law nor future samples; minimax here ranges over unrestricted measurable
full-data estimators, not over last-iterate learners. -/
@[expose] public section
namespace LastIterate.ClassicalSteps
open Set MeasureTheory Real WorstCase AffineMinimax
def ClassicalBounds (d : ℕ) (K : ℝ) : Prop :=
  (∀ {n : ℕ} {D G η : ℝ} (hn : 0<n) (_ : 0<D) (_ : 0<G) (_ : 0<η) (b : Bool),
     ∃ A : Learner d n D G η,ClassicalRun (D:=D) (G:=G) (η:=η) b hn A) ∧
  (∀ {n : ℕ} {D G : ℝ} {b : Bool} (hn : 0<n) (_ : 0<D) (_ : 0<G),
     let η := D/(G*sqrt n)
     ∀ (A : Learner d n D G η) (_ : ClassicalRun (D:=D) (G:=G) (η:=η) b hn A)
       (I : Instance d D G),mean (η:=η) A I≤K*(D*G/sqrt n)) ∧ TunedPAC d K ∧
  (∀ {n : ℕ} {D G η : ℝ} {b : Bool} (hn : 0<n) (_ : 0<D) (_ : 0<G) (_ : 0<η)
      (A : Learner d n D G η) (_ : ClassicalRun (D:=D) (G:=G) (η:=η) b hn A),
     (1/40)*meanRate n D G η≤worstMean (D:=D) (G:=G) (η:=η) A ∧
     worstMean (D:=D) (G:=G) (η:=η) A≤K*meanRate n D G η ∧
     ∀ δ : ℝ, 0<δ → δ≤1/8 →
       (1/40)*quantRate n D G η δ≤worstQuant (D:=D) (G:=G) (η:=η) A δ ∧
       worstQuant (D:=D) (G:=G) (η:=η) A δ≤K*quantRate n D G η δ) ∧
  (∀ {n : ℕ} {D G : ℝ} (_ : 0<n) (_ : 0<D) (_ : 0<G),
    ENNReal.ofReal (D*G/(32*sqrt n)) ≤ ⨅ A : FullLearner d n D G,worstExpected (D:=D) (G:=G) A) ∧
  (∀ {n : ℕ} {D G δ : ℝ} (_ : 0<n) (_ : 0<D) (_ : 0<G) (_ : 0<δ) (_ : δ≤1/8),
    ENNReal.ofReal ((D*G*min 1 (sqrt (log (exp 1/δ)/n)))/8) ≤
      ⨅ A : FullLearner d n D G,worstQuantile (D:=D) (G:=G) A δ)

theorem classical_of_mean {d : ℕ} (hd : 0<d) {C : ℝ} (hm : FixedMean d C)
    (hsharp : ∃ S : ℝ,0<S ∧ FixedSharp d (1/40) S) :
    ∃ K : ℝ,0<K ∧ ClassicalBounds d K := by
  obtain ⟨P,hP,pac⟩ := tuned_pac hd
  obtain ⟨S,_,sharp⟩ := hsharp
  let K := max P (max (2*C) S)
  have hKP : P≤K := le_max_left ..
  have hKC : 2*C≤K := (le_max_left ..).trans (le_max_right ..)
  have hKS : S≤K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,hP.trans_le hKP,?_,?_,?_,?_,?_,?_⟩
  · intro n D G η hn _ hG hη b
    cases b with
    | true => exact ⟨_,public_exact MinimaxUpper.unitSeed hn hη hG.le⟩
    | false => exact public_projected MinimaxUpper.unitSeed hn hη hG.le
  · intro n D G b hn hD hG η A hr I
    exact (tuned_mean_of_fixed hm hn hD hG hr I).trans (mul_le_mul_of_nonneg_right hKC (by positivity))
  · intro D G δ n b hn hD hG hδ hδ' η A hr I
    apply (pac hn hD hG hδ hδ' A hr I).trans
    refine measureReal_mono ?_ (measure_ne_top _ _); intro w hw
    have h : 0≤D*G*min 1 (sqrt (log (exp 1/δ)/n)) := mul_nonneg (by positivity) (le_min zero_le_one (sqrt_nonneg _))
    exact LE.le.trans (b:=P*_) hw (mul_le_mul_of_nonneg_right hKP h)
  · intro n D G η b hn hD hG hη A hr
    obtain ⟨⟨h₁,h₂⟩,hp⟩ := sharp hn hD hG hη A (classical_admissible hη hr)
    have ha : 0≤min (D*G) (D^2/(n*η)) := le_min (by positivity) (by positivity)
    have hb : 0≤η*G^2 := by positivity
    refine ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right hKS (add_nonneg ha hb)),?_⟩
    intro δ hδ hδ'
    have hl := zero_le_one.trans (log_delta hδ (by linarith : δ<1))
    have hnon := add_nonneg ha (mul_nonneg hb (le_min (Nat.cast_nonneg n) hl))
    exact ⟨(hp δ hδ hδ').1,(hp δ hδ hδ').2.trans (mul_le_mul_of_nonneg_right hKS hnon)⟩
  · intro n D G hn hD hG;exact (MinimaxUpper.minimax_all (δ:=1/8) hd hn hD hG (by norm_num) le_rfl).1
  · intro n D G δ hn hD hG hδ hδ';exact (MinimaxUpper.minimax_all hd hn hD hG hδ hδ').2.2.1

theorem classical_from_expected {C : ℝ} (hC : 0<C) (he : InitialExpected.{0,0} C) :
    ∀ d : ℕ,0<d → ∃ K : ℝ,0<K ∧ ClassicalBounds d K := by
  intro d hd
  obtain ⟨_,_,hm⟩ := fixed_mean_of_expected hC he hd
  exact classical_of_mean hd hm (sharp_from_expected hC he d hd)
theorem classical_via_second {d : ℕ} (hd : 0<d) : ∃ K : ℝ,0<K ∧ ClassicalBounds d K := by
  obtain ⟨_,_,hm⟩ := fixed_mean_via_second hd
  exact classical_of_mean hd hm (sharp_via_second hd)
theorem classical_methods {d : ℕ} (hd : 0<d) : ∃ K : ℝ,0<K ∧ ClassicalBounds d K := by
  obtain ⟨C,hC,he,_,_⟩ := last_iterate_complete.{0,0}
  obtain ⟨_,_,hm⟩ := fixed_mean_of_expected hC he hd
  exact classical_of_mean hd hm (sharp hd)
end LastIterate.ClassicalSteps
