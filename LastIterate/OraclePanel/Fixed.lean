module
public import LastIterate.OraclePanel.Assembly
/-! Fixed-prescription theorem with universal numerical constants. Both
the motion and innovation scales are fixed before the probability space,
dimension, horizon, enlarged history, or chosen oracle kernel. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace
universe v a

theorem oracle_fixed (C₀ A : ℝ) (hC₀ : 0<C₀) :
    ∃ c C γ : ℝ,∃ Q : ℕ, 0<c ∧ 0<C ∧ 0<γ ∧ γ≤1 ∧ 8≤Q ∧
      (∃ cₛ Cₛ : ℝ,0<cₛ ∧ 0<Cₛ ∧ OneSidedSignConclusions.{0} cₛ Cₛ γ Q) ∧
      FixedOracleUniform.{v,a} C₀ A c C γ Q := by
  obtain ⟨cₛ,Cₛ,γ,Q,hcₛ,hCₛ,hγ,hQ,hs⟩ := sign_theorem_complete.{0}
  let Av := 1+|A|
  have hA : 0<Av := by dsimp [Av];positivity
  have hle : A≤Av := (le_abs_self A).trans (by dsimp [Av];linarith)
  let K := exp 1*C₀
  let c := min cₛ (3*γ/4)
  let C := max 8 (max Cₛ (max (32*floorCoeff K Av) (floorCoeff K Av+20*K+K^2+1)))
  have hK : 0<K := mul_pos (exp_pos _) hC₀
  have hC : 8≤C := le_max_left .. 
  have hCs : Cₛ≤C := (le_max_left ..).trans (le_max_right ..)
  have hC₁ : 32*floorCoeff K Av ≤ C := ((le_max_left ..).trans (le_max_right ..)).trans (le_max_right ..)
  have hC₂ : floorCoeff K Av+20*K+K^2+1 ≤ C := ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..)
  refine ⟨c,C,γ,Q,lt_min hcₛ (by positivity),by linarith,hγ,hs.gamma_le_one hcₛ (by omega),hQ,
    ⟨cₛ,Cₛ,hcₛ,hCₛ,hs⟩,?_⟩
  intro Ω T mΩ mT P hP d k r n H F η ℱ W hW o hη hd s J t hJ hstart ht hT hr u v hu I hI hm
    row ha hl hind w g b X U κ hκ Cpl hf
  have hdim : Cₛ*((d:ℝ)+k+1) ≤ r := (mul_le_mul_of_nonneg_right hCs (by positivity)).trans
    ((mul_le_mul_of_nonneg_left (by linarith : (d:ℝ)+k+1 ≤ d+k+2) (by linarith)).trans hr)
  have hbudget :
      (((exp (-u)+r*(2*exp (-u)))+r*(3*exp (-u)))+exp (-(3/4:ℝ)*γ*r)+exp (-cₛ*r)) ≤
        C*(r+1)*exp (-u)+C*exp (-c*r) := by
    have h₁ : exp (-(3/4:ℝ)*γ*r) ≤ exp (-c*r) := exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right (min_le_right cₛ (3*γ/4)) (Nat.cast_nonneg r)
      dsimp [c]; linarith only [hh])
    have h₂ : exp (-cₛ*r) ≤ exp (-c*r) := exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right (min_le_left cₛ (3*γ/4)) (Nat.cast_nonneg r)
      dsimp [c]; linarith only [hh])
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hC (show 0≤((r:ℝ)+1)*exp (-u) by positivity),
      mul_le_mul_of_nonneg_right hC (exp_pos (-c*r)).le,(exp_pos (-u)).le,(exp_pos (-c*r)).le,mul_nonneg (Nat.cast_nonneg r) (exp_pos (-u)).le]
  by_cases hv : 0≤v
  · have hf' (i : Fin r) : ForecastCompare P ℱ W o hη n (2*(t*Q^i.val)) Av := by
      obtain ⟨ξ,h₁,h₂,h₃,h₄⟩ := hf i
      exact ⟨ξ,h₁,h₂,fun l hl' ↦ (h₃ l hl').mono (fun _ hh ↦ hh.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))),h₄⟩
    obtain ⟨B,hB,hbound,hend⟩ := assemble ℱ W hW o hη hd hJ hstart ht (by omega : 0<Q) hT
      hK hA hu hv hγ hC₁ hC₂ hs hdim I hI hm row ha hl hind Cpl hf'
    exact ⟨B,hB,hbound.trans (.of_forall fun _ ↦ hbudget),hend⟩
  · refine ⟨∅,@MeasurableSet.empty _ (ℱ n ⊔ MeasurableSpace.comap row inferInstance),?_,
      .of_forall fun _ _ _ hv' ↦ (hv ((abs_nonneg _).trans hv'.1)).elim⟩
    simp only [CondSmall,Set.indicator_empty',condExp_zero,Filter.EventuallyLE]
    exact .of_forall fun _ ↦ by change 0≤_;positivity
end LastIterate.OraclePanel
