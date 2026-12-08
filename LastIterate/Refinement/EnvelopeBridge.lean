module
public import LastIterate.Refinement.RunPairs
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Set Real Finset MeasureTheory Filter
open scoped BigOperators
variable {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ}
theorem moreau_continuous (o : ProxObjective H F) {b : ℝ} (hb : 0<b) :
    Continuous (moreau o b hb) := by
  obtain ⟨L,hL⟩ := o.lipschitz
  have hF := hL.continuousOn.comp_continuous (o.prox_and_residual_lipschitz hb).1.continuous
    (fun x ↦ (o.prox_spec hb x).1)
  exact hF.add (((o.proxDisplacement_lipschitz hb).continuous.pow 2).div_const _)

@[expose] noncomputable def halfScale (b : ℝ) (j : ℕ) : ℝ := b/2^j
theorem halfScale_pos {b : ℝ} (hb : 0<b) (j : ℕ) : 0<halfScale b j := by unfold halfScale; positivity
theorem halfScale_succ (b : ℝ) (j : ℕ) : halfScale b (j+1)=halfScale b j/2 := by simp [halfScale,pow_succ,div_div]
theorem halfScale_le {b : ℝ} (hb : 0≤b) (j : ℕ) : halfScale b j≤b :=
  div_le_self hb (one_le_pow₀ (by norm_num))

@[expose] noncomputable def halfGap (o : ProxObjective H F) (b : ℝ) (hb : 0<b) (x : Euc d) : ℝ :=
  moreau o (b/2) (half_pos hb) x-moreau o b hb x

theorem bridge_halvings (o : ProxObjective H F) {b a : ℝ} (hb : 0<b) (t : ℕ) (ha : halfScale b t≤a)
    (hab : a≤b) (x : Euc d) :
    0≤moreau o a ((halfScale_pos hb t).trans_le ha) x-moreau o b hb x ∧
    moreau o a ((halfScale_pos hb t).trans_le ha) x-moreau o b hb x ≤
      ∑ j∈range t,halfGap o (halfScale b j) (halfScale_pos hb j) x := by
  have he : ∀ k, (∑ j∈range k,halfGap o (halfScale b j) (halfScale_pos hb j) x)=
      moreau o (halfScale b k) (halfScale_pos hb k) x-moreau o b hb x := by
    intro k; induction k with
    | zero => simp [halfScale]
    | succ k ih =>
      rw [sum_range_succ,ih]
      simp only [halfGap,halfScale_succ]; ring
  rw [he]; exact ⟨sub_nonneg.mpr (moreau_antitone o ((halfScale_pos hb t).trans_le ha) hab x),
    sub_le_sub_right (moreau_antitone o (halfScale_pos hb t) ha x) _⟩

variable {Ω : Type*} {n : ℕ}
theorem terminal_residual_le_radius (o : ProxObjective H F) (X : ℕ → Ω → Euc d) (w : Ω)
    {b : ℝ} (hb : 0<b) {j : ℕ} (hbj : b≤j) (hj : j≤n) :
    o.proxDisplacement b (X n w) ≤ rowRadius o X n j w := by
  have hjpos := hb.trans_le hbj
  have h1 := (o.proxDisplacement_lipschitz hjpos).norm_sub_le (X n w) (X (n-j) w)
  rw [Real.norm_eq_abs,NNReal.coe_one,one_mul] at h1
  have hh := lagDiameter_spec X n j w (le_refl j)
  rw [Nat.sub_add_cancel hj] at hh
  have hm := o.proxDisplacement_mono hb hbj (X n w)
  dsimp [rowRadius]
  linarith only [hm,(le_abs_self _).trans h1,hh]

theorem halfGap_sq_large (o : ProxObjective H F) (X : ℕ → Ω → Euc d) (w : Ω)
    {b : ℝ} (hb : 1≤b) (hn : b≤n) :
    (halfGap o b (zero_lt_one.trans_le hb) (X n w))^2 ≤ (rowRadius o X n ⌈b⌉₊ w)^4/(⌈b⌉₊:ℝ)^2 := by
  let j := ⌈b⌉₊
  have hpos : 0<b := zero_lt_one.trans_le hb
  have hbj : b≤(j:ℝ) := Nat.le_ceil b
  have hjn : j≤n := Nat.ceil_le.mpr hn
  have hj2 : (j:ℝ)≤2*b := by linarith only [Nat.ceil_lt_add_one hpos.le,hb]
  have hR := terminal_residual_le_radius o X w hpos hbj hjn
  have hu := moreau_halving o hpos (X n w)
  have hr₀ : 0≤o.proxDisplacement b (X n w) := by rw [o.proxDisplacement_eq hpos]; positivity
  have hr := pow_le_pow_left₀ hr₀ hR 2
  have hq : halfGap o b hpos (X n w) ≤ (rowRadius o X n j w)^2/j :=
    hu.2.trans ((div_le_div_of_nonneg_right hr (by positivity)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (hpos.trans_le hbj) hj2))
  have h₀ : 0≤halfGap o b hpos (X n w) := hu.1
  simpa only [j,div_pow,← pow_mul,show 2*2=4 by decide] using pow_le_pow_left₀ h₀ hq 2

theorem halfGap_sq_small (o : ProxObjective H F) (hLip : ∀ x∈H,∀ y∈H,|F x-F y|≤‖x-y‖)
    {b : ℝ} (hb : 0<b) (h1 : b≤1) {x : Euc d} (hx : x∈H) : (halfGap o b hb x)^2≤1 := by
  have he := moreau_halving o hb x
  have hr := prox_cap o hLip hb hx
  have hlow : 0≤o.proxDisplacement b x := by rw [o.proxDisplacement_eq hb]; positivity
  have hsq := pow_le_pow_left₀ hlow hr 2
  have ht : halfGap o b hb x ≤ 1 := he.2.trans ((div_le_one (by positivity)).mpr (by
    nlinarith only [hsq,mul_le_mul_of_nonneg_left h1 hb.le,hb.le]))
  have h₀ : 0≤halfGap o b hb x := he.1
  simpa only [one_pow] using pow_le_pow_left₀ h₀ ht 2
end LastIterate.Refinement
