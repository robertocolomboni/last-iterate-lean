module
public import LastIterate.Moments.RareLaw
import all LastIterate.Schedules.Walk
import all LastIterate.Schedules.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Terminal projection on the literal iid finite cube and failure at the
prescribed confidence level (source 4930–4944). -/
public section
namespace LastIterate.Moments.Rare
open MeasureTheory Set Real AffineTesting Filter
open scoped Topology
noncomputable section

@[expose] def update (n : ℕ) (D M w : ℝ) (z : Bool) :=
  Schedules.clip D (w-eta n D M*slope n M z)

@[expose] def walk (n : ℕ) (D M : ℝ) (z : Fin n → Bool) : ℕ → ℝ
  | 0 => D
  | t+1 => if h : t<n then update n D M (walk n D M z t) (z ⟨t,h⟩) else walk n D M z t

theorem walk_mem (n : ℕ) {D : ℝ} (hD : 0≤D) (M : ℝ) (z : Fin n → Bool) :
    ∀ t,walk n D M z t ∈ Icc 0 D
  | 0 => ⟨hD,le_rfl⟩
  | t+1 => by
    rw [walk]
    split
    · exact Schedules.clip_mem hD _
    · exact walk_mem n hD M z t

theorem log_one {n : ℕ} (hn : 16≤n) : 1≤log n :=
  (le_log_iff_exp_le (by exact_mod_cast (show 0<n by omega))).mpr
    (Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3≤n by omega)))

theorem eta_pos {n : ℕ} (hn : 16≤n) {D M : ℝ} (hD : 0<D) (hM : 0<M) : 0<eta n D M := by
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  exact div_pos hD (mul_pos hM (sqrt_pos.mpr (mul_pos hp (zero_lt_one.trans_le (log_one hn)))))

/-- The displayed projection is both the projected-gradient step and the
unique exact affine prox, not just a process satisfying a comparison. -/
theorem update_methods {n : ℕ} (hn : 16≤n) {D M : ℝ} (hD : 0<D) (hM : 0<M) (w : ℝ) (z : Bool) :
    IsMinOn (fun v ↦ (v-(w-eta n D M*slope n M z))^2) (Icc 0 D) (update n D M w z) ∧
    IsMinOn (fun v ↦ loss n M v z+(v-w)^2/(2*eta n D M)) (Icc 0 D) (update n D M w z) := by
  refine ⟨isMinOn_iff.mpr (fun v hv ↦ ?_),Schedules.prox_argmin hD.le (eta_pos hn hD hM) _ _⟩
  have hv' := Schedules.clip_variational hD.le (w-eta n D M*slope n M z) hv
  unfold update
  nlinarith only [hv',sq_nonneg (v-Schedules.clip D (w-eta n D M*slope n M z))]

theorem jump_formula {n : ℕ} (hn : 16≤n) {D M : ℝ} (hM : 0<M) :
    eta n D M*g n M*sqrt n = D/(sqrt (2-p n)*sqrt (log n)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h₁ : 0<2-p n := by linarith [(p_range hn).2]
  have h₂ : 0<log n := zero_lt_one.trans_le (log_one hn)
  rw [eta,g,sqrt_mul hn'.le]
  field_simp

theorem terminal_jump {n : ℕ} (hn : 16≤n) {D M w : ℝ} (hD : 0<D) (hM : 0<M) (hw : 0≤w) :
    eta n D M*g n M*sqrt n ≤ update n D M w true := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : sqrt (p n)=1/sqrt n := by simp [p]
  have h₁ : 1≤sqrt (2-p n) := by rw [Real.le_sqrt (by norm_num) (by linarith [(p_range hn).2])]; linarith [(p_range hn).2]
  have h₂ : 1≤sqrt (log n) := by simpa using Real.sqrt_le_sqrt (log_one hn)
  rw [update,Schedules.clip]
  apply le_min
  · apply le_trans ?_ (le_max_left ..)
    simp only [slope,↓reduceIte,hp,div_div_eq_mul_div,div_one]
    nlinarith
  · rw [jump_formula hn hM]
    exact div_le_self hD.le (one_le_mul_of_one_le_of_one_le h₁ h₂)

theorem terminal_loss {n : ℕ} (hn : 16≤n) {D M w : ℝ} (hD : 0<D) (hM : 0<M) (hw : 0≤w) :
    D*M/(4*sqrt (log n)) ≤ excessRisk (Icc 0 D) (μ n hn) (loss n M) (update n D M w true) := by
  have hs : 0<sqrt (log n) := sqrt_pos.mpr (zero_lt_one.trans_le (log_one hn))
  have ha : 0<2-p n := by linarith [(p_range hn).2]
  have he : 0≤eta n D M*g n M*sqrt n := mul_nonneg (mul_nonneg (eta_pos hn hD hM).le (gain_pos hn hM).le) (sqrt_nonneg _)
  rw [excess hn hD.le hM]
  refine le_trans ?_ (mul_le_mul (mean_lower hn hM) (terminal_jump hn hD hM hw) he
    ((div_nonneg (gain_pos hn hM).le (by norm_num)).trans (mean_lower hn hM)))
  rw [jump_formula hn hM,g]
  field_simp
  linarith only [Real.sq_sqrt ha.le,(p_range hn).1]

theorem rare_terminal {n : ℕ} (hn : 16≤n) {D M : ℝ} (hD : 0<D) (hM : 0<M) :
    1/(n:ℝ) ≤ (draws n hn).real {z | D*M/(4*sqrt (log n)) ≤
      excessRisk (Icc 0 D) (μ n hn) (loss n M) (walk n D M z n)} := by
  let i : Fin n := ⟨n-1,by omega⟩
  have hp := Schedules.preimage_real (measurePreserving_eval (fun _ : Fin n ↦ μ n hn) i)
    (measurableSet_singleton true)
  rw [AffineTesting.law_atom,(weights n hn).1] at hp
  change p n ≤ _
  rw [← hp]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  have hi : z i=true := hz
  have ht : n-1+1=n := by omega
  have hw : walk n D M z n=update n D M (walk n D M z (n-1)) true := by
    conv_lhs => arg 5; rw [← ht]
    rw [walk]
    split
    · rw [show z ⟨n-1,by omega⟩=true from hi]
    · omega
  change _ ≤ excessRisk _ _ _ _
  rw [hw]
  exact terminal_loss hn hD hM (walk_mem n hD.le M z _).1

end
end LastIterate.Moments.Rare
