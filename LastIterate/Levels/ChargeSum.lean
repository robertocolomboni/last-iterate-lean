module

public import LastIterate.Levels.VisitCover

/-! Explicit absorption of the dimension-dependent direction count into
the Gaussian charge, and countable subadditivity with summable real bounds. -/

public section
namespace LastIterate
open Set Real MeasureTheory

theorem steep_charge_absorb (d a b : ℕ) (z : ℝ) (hz : 10^12*(1+sqrt d)≤z) :
    exp (-(9/131072)*(steepBin z b*2^(a-1))^2) *
      (2*(2:ℝ)^(100*(d+1)*(1+a+b))) ≤
      exp (-(z^2/10^13))*(1/2:ℝ)^(a+b) := by
  let k := b+(a-1)
  let t := (2:ℝ)^k
  let H := 100*(d+1)*(1+a+b)
  let S := 1+a+b
  have hs₀ : (1:ℝ)≤S := by dsimp [S];exact_mod_cast (by omega : 1≤1+a+b)
  have hk : 1+a+b≤2*(1+k) := by dsimp [k];omega
  have htk : 1+k≤2^k := by have h : k<2^k := Nat.lt_two_pow_self;omega
  have hSt : (S:ℝ)≤2*t := by
    have hnat : S≤2*2^k := hk.trans (Nat.mul_le_mul_left 2 htk)
    dsimp [t];exact_mod_cast hnat
  have ht : 1≤t := one_le_pow₀ (by norm_num)
  have hs' : (S:ℝ)≤2*t^2 := by nlinarith only [hSt,mul_nonneg (zero_le_one.trans ht) (sub_nonneg.mpr ht)]
  have hent : 1+(H:ℝ)+(a+b) ≤ (101*((d:ℝ)+1)+1)*S := by
    dsimp [H,S]
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) a,Nat.cast_nonneg (α := ℝ) b]
  have hsq : 10^24*((d:ℝ)+1) ≤ z^2 := by
    have hx := pow_le_pow_left₀ (show 0≤(10:ℝ)^12*(1+sqrt d) by positivity) hz 2
    nlinarith only [hx,sq_sqrt (Nat.cast_nonneg d),sqrt_nonneg (d:ℝ)]
  have habs : (101*((d:ℝ)+1)+1)*S + z^2/10^13 ≤ z^2/10^12*S := by
    have hz' : 101*((d:ℝ)+1)+1 ≤ z^2/(2*10^12) := by nlinarith only [hsq,Nat.cast_nonneg (α := ℝ) d]
    have hh := mul_le_mul_of_nonneg_right hz' (zero_le_one.trans hs₀)
    have hr := le_mul_of_one_le_right (sq_nonneg z) hs₀
    linarith only [hh,hr,sq_nonneg z]
  have hraw : z^2/10^12*S ≤ (9/131072)*(steepBin z b*2^(a-1))^2 := by
    have he : steepBin z b*2^(a-1)=z/1248*t := by dsimp [steepBin,t,k];rw [pow_add];ring
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left hs' (sq_nonneg z)
    nlinarith only [h1,mul_nonneg (sq_nonneg z) (sq_nonneg t)]
  have h2 : (2:ℝ)≤exp 1 := by linarith only [add_one_le_exp 1]
  have hpow : 2*2^H*2^(a+b) ≤ exp (1+(H:ℝ)+(a+b)) := by
    rw [show (1+(H:ℝ)+(a+b))=(((1+H+(a+b):ℕ):ℝ)*1) by push_cast;ring,exp_nat_mul]
    simpa only [pow_add,pow_one] using pow_le_pow_left₀ (by norm_num) h2 (1+H+(a+b))
  let q := -(9/131072)*(steepBin z b*2^(a-1))^2
  have he : exp q*(2*2^H)*2^(a+b) ≤ exp (-(z^2/10^13)) := calc
    _ = exp q*(2*2^H*2^(a+b)) := by ring
    _ ≤ exp q*exp (1+(H:ℝ)+(a+b)) := mul_le_mul_of_nonneg_left hpow (exp_pos _).le
    _ = _ := (exp_add ..).symm
    _ ≤ _ := exp_le_exp.mpr (by dsimp [q];linarith only [hent,habs,hraw])
  change exp q*(2*2^H) ≤ _
  rw [one_div,inv_pow,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr he

theorem probReal_iUnion_geometric {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (f : ℕ → Set Ω) {K : ℝ} (hK : 0≤K)
    (hf : ∀ i, P.real (f i)≤K*(1/2:ℝ)^i) : P.real (⋃ i, f i)≤K*2 := by
  have hs := hasSum_geometric_two.mul_left K
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [← hs.tsum_eq,ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs.summable]
  refine (measure_iUnion_le f).trans (tsum_le_tsum (fun i ↦ ?_))
  rw [← ofReal_measureReal (μ := P) (s := f i)]
  exact ENNReal.ofReal_le_ofReal (hf i)

end LastIterate
