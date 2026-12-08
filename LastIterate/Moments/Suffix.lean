module
public import LastIterate.Moments.Comparison
public import LastIterate.Moments.Harmonic
import all LastIterate.PopulationRisk
import Mathlib.Tactic.FieldSimp

/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Moments
open MeasureTheory Set Filter Real
open scoped BigOperators
variable {Ω Z E : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z}
    [IsProbabilityMeasure μ] {H : Set E} {loss : E → Z → ℝ} {L : Z → ℝ}
    {η M D : ℝ} {n : ℕ} {x₀ : H} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : Fin n → Ω → Z}

theorem moments_suffix (l : SampleObjective H μ loss L) (r : Trajectory P μ H loss L η n x₀ seed W z)
    (hη : 0<η) (hM : (∫ z,L z^2 ∂μ)≤M^2)
    (hD : ∃ u : H, IsMinOn (populationRisk μ loss) H u ∧ ‖x₀.val-u.val‖≤D) :
    (∫ ω,excessRisk H μ loss (W n ω) ∂P) ≤
      D^2/(2*((n:ℝ)+1)*η) + η*M^2*(1+harmonic n)/2 := by
  obtain ⟨u,hmin,hd⟩ := hD
  let e (t : ℕ) := (∫ ω,populationRisk μ loss (W t ω) ∂P)-populationRisk μ loss u
  have hn : 0<(n:ℝ)+1 := by positivity
  have heq : (∫ ω,excessRisk H μ loss (W n ω) ∂P)=e n := by
    simp only [excessRisk,optimalRisk_eq_of_min u.2 hmin,e]
    rw [integral_sub (l.risk_integrable (r.meas le_rfl) (r.state_L2 l hη n le_rfl)) (integrable_const _),integral_const]
    simp
  rw [heq]
  have hfull : suffixMean e n (n+1)≤D^2/(2*((n:ℝ)+1)*η)+η*M^2/2 := by
    have henergy : energy P (W 0) (fun _ ↦ u)=‖x₀.val-u.val‖^2 := by
      change (∫ ω,‖(W 0 ω:E)-u‖^2 ∂P)=_
      calc
        _ = ∫ _ : Ω, ‖x₀.val-u.val‖^2 ∂P := integral_congr_ae (r.initial.mono (fun _ hw ↦ by rw [hw]))
        _ = _ := by simp
    have hb := r.suffix_comparison l hη hM (s := 0) (U := fun _ ↦ u) (Nat.zero_le n) measurable_const
      (integrable_energy (r.state_L2 l hη 0 (Nat.zero_le n)) (memLp_const u.val))
    simp only [integral_const,probReal_univ,one_smul,henergy,Nat.sub_zero,Nat.cast_add_one] at hb
    change (∑ t ∈ Finset.Ico 0 (n+1),e t)≤_ at hb
    rw [suffixMean,Nat.sub_self,Nat.cast_add_one,div_le_iff₀ hn]
    have hb' := hb.trans (add_le_add (div_le_div_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (x₀.val-u.val)]) hd)
      (by positivity : 0≤2*η)) le_rfl)
    refine hb'.trans_eq ?_
    field_simp
  have hpairs (k : ℕ) (_hk : 0<k) (hkn : k≤n) :
      (∑ t ∈ Finset.Ico (n-k) (n+1),(e t-e (n-k)))≤((k:ℝ)+1)*(η*M^2/2) := by
    let s := n-k
    have hs : s≤n := Nat.sub_le .. 
    have hd0 : Integrable (fun ω ↦ ‖(W s ω:E)-W s ω‖^2) P := by simp
    have hc := r.suffix_comparison l hη hM hs (r.adapted s hs) hd0
    have he0 : energy P (W s) (W s)=0 := by simp [energy]
    rw [he0,zero_div,zero_add,show n-s+1=k+1 by dsimp [s]; omega,Nat.cast_add_one] at hc
    calc _ = ∑ t ∈ Finset.Ico s (n+1), ((∫ ω,populationRisk μ loss (W t ω) ∂P)-
             (∫ ω,populationRisk μ loss (W s ω) ∂P)) := Finset.sum_congr rfl (fun _ _ ↦ by dsimp [e,s]; ring)
         _ ≤ _ := hc.trans_eq (by ring)
  exact (suffix_harmonic e n hfull hpairs).trans_eq (by ring)

@[expose] noncomputable def tuned (n : ℕ) (D M : ℝ) :=
  D/(M*sqrt (((n:ℝ)+1)*(1+harmonic n)))

theorem moments_suffix_tuned (l : SampleObjective H μ loss L)
    (r : Trajectory P μ H loss L (tuned n D M) n x₀ seed W z) (hD : 0<D) (hM : 0<M)
    (hsecond : (∫ z,L z^2 ∂μ)≤M^2)
    (hd : ∃ u : H, IsMinOn (populationRisk μ loss) H u ∧ ‖x₀.val-u.val‖≤D) :
    (∫ ω,excessRisk H μ loss (W n ω) ∂P) ≤ D*M*sqrt ((1+harmonic n)/((n:ℝ)+1)) := by
  have hn : 0<(n:ℝ)+1 := by positivity
  have hh : 0≤harmonic n := Finset.sum_nonneg (fun k _ ↦ by positivity)
  have hH : 0<1+harmonic n := by linarith
  have hs : 0<sqrt (((n:ℝ)+1)*(1+harmonic n)) := sqrt_pos.mpr (mul_pos hn hH)
  refine (moments_suffix l r (div_pos hD (mul_pos hM hs)) hsecond hd).trans_eq ?_
  rw [tuned,sqrt_mul hn.le,sqrt_div hH.le]
  have hs₁ := sqrt_pos.mpr hn
  have hs₂ := sqrt_pos.mpr hH
  field_simp
  nlinarith only [sq_sqrt hn.le,sq_sqrt hH.le,
    congrArg (fun x : ℝ ↦ x*(1+harmonic n)) (sq_sqrt hn.le),
    congrArg (fun x : ℝ ↦ ((n:ℝ)+1)*x) (sq_sqrt hH.le)]

end LastIterate.Moments
