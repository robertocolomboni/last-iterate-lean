module
public import LastIterate.Manuscript.ConstantEmbedding
import all LastIterate.Manuscript.ConstantEmbedding
import all LastIterate.Manuscript.AverageConfidence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The two literal step calibrations and integer confidence grids of the
bounded-domain proposition. Both asymptotics are for the actual cost. -/
public section
namespace LastIterate.ConstantConfidence
open Set MeasureTheory Real Filter ConfidenceScalar
open scoped Topology

noncomputable def polynomialRange (n : ℕ) : Set ℝ := Icc (1/(n:ℝ)) (1/8)
noncomputable def fullRange : Set ℝ := Ioc 0 (1/8)
noncomputable def root6 (x : ℝ) := x^(1/6:ℝ)

theorem root6_pow {x : ℝ} (hx : 0≤x) : (root6 x)^6=x := by
  rw [root6,←rpow_natCast,←rpow_mul hx];norm_num
theorem root6_sqrt {x : ℝ} (hx : 0≤x) : sqrt x=(root6 x)^3 := by
  rw [root6,sqrt_eq_rpow,←rpow_natCast,←rpow_mul hx];norm_num
theorem root6_twothirds {x : ℝ} (hx : 0≤x) : x^(2/3:ℝ)=(root6 x)^4 := by
  rw [root6,←rpow_natCast,←rpow_mul hx];norm_num

theorem polynomial_calibration {n : ℕ} (hn : 0<n) (hlog : 1≤log (n:ℝ))
    {δ : ℝ} (hδ : δ∈polynomialRange n) :
    let q := (log (n:ℝ))^(1/4:ℝ)
    let α := 1/(sqrt (n:ℝ)*q)
    min 1 (1/((n:ℝ)*α)+α*log (exp 1/δ))≤3*q*min 1 (sqrt (log (exp 1/δ)/n)) := by
  intro q α
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hdpos : 0<δ := (by positivity : 0<1/(n:ℝ)).trans_le hδ.1
  have hd1 : δ<1 := hδ.2.trans_lt (by norm_num)
  let L := log (exp 1/δ)
  let s := sqrt (n:ℝ)
  let t := sqrt L
  have hL₁ : 1≤L := WorstCase.log_delta hdpos hd1
  have hL : 0<L := by linarith
  have hLtop : L≤1+log (n:ℝ) := by
    have hi : 1/δ≤(n:ℝ) := (div_le_iff₀ hdpos).mpr (by
      have hh := (div_le_iff₀ hn').mp hδ.1
      simpa [mul_comm] using hh)
    dsimp [L]
    rw [show exp 1/δ=exp 1*(1/δ) by ring,log_mul (exp_ne_zero _) (by positivity),log_exp]
    linarith only [log_le_log (by positivity : 0<1/δ) hi]
  have hLn : L≤n := by linarith only [hLtop,log_le_sub_one_of_pos hn']
  have hq : 0<q := rpow_pos_of_pos (by linarith) _
  have hq4 : q^4=log (n:ℝ) := fourth_power (by linarith)
  have hs : 0<s := sqrt_pos.mpr hn'
  have hs2 : s^2=n := sq_sqrt hn'.le
  have ht : 0<t := sqrt_pos.mpr hL
  have ht1 : 1≤t := one_le_sqrt.mpr hL₁
  have ht2 : t^2=L := sq_sqrt hL.le
  have htbound : t≤2*q^2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hLtop,hlog,hq4]
  have hts : t≤s := sqrt_le_sqrt hLn
  have hrate : min 1 (sqrt (L/n))=t/s := by
    rw [sqrt_div hL.le]
    exact min_eq_right ((div_le_one hs).mpr hts)
  have he : 1/((n:ℝ)*α)+α*L=(q+L/q)/s := by
    rw [←hs2]
    change 1/(s^2*(1/(s*q)))+(1/(s*q))*L=(q+L/q)/s
    field_simp
  change min 1 (1/((n:ℝ)*α)+α*L)≤3*q*min 1 (sqrt (L/n))
  rw [hrate,he]
  apply (min_le_right _ _).trans
  have hx : L/q≤2*q*t := by
    rw [div_le_iff₀ hq,←ht2]
    nlinarith only [mul_le_mul_of_nonneg_right htbound ht.le]
  rw [show 3*q*(t/s)=(3*q*t)/s by ring]
  apply div_le_div_of_nonneg_right _ hs.le
  nlinarith only [hx,mul_le_mul_of_nonneg_right ht1 hq.le]

theorem full_calibration {n : ℕ} (hn : 0<n) {δ : ℝ} (hδ : δ∈fullRange) :
    let r := root6 (n:ℝ)
    let α := 1/r^4
    min 1 (1/((n:ℝ)*α)+α*log (exp 1/δ))≤
      2*r*min 1 (sqrt (log (exp 1/δ)/n)) := by
  intro r α
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn' : 0<(n:ℝ) := by linarith
  have hr : 0<r := rpow_pos_of_pos hn' _
  have hr1 : 1≤r := one_le_rpow hn₁ (by norm_num)
  have hr6 : r^6=n := root6_pow hn'.le
  have hs : sqrt (n:ℝ)=r^3 := root6_sqrt hn'.le
  let L := log (exp 1/δ)
  let t := sqrt L
  have hL1 : 1≤L := WorstCase.log_delta hδ.1 (hδ.2.trans_lt (by norm_num))
  have hL : 0<L := by linarith
  have ht : 0<t := sqrt_pos.mpr hL
  have ht1 : 1≤t := one_le_sqrt.mpr hL1
  have ht2 : t^2=L := sq_sqrt hL.le
  have hroot : sqrt (L/n)=t/r^3 := by rw [sqrt_div hL.le,hs]
  change min 1 (1/((n:ℝ)*α)+α*L)≤2*r*min 1 (sqrt (L/n))
  rw [hroot]
  by_cases hLsmall : L≤r^4
  · have htt : t≤r^2 := sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hLsmall]⟩
    have htr : t/r^3≤1 := by
      apply (div_le_one (by positivity)).mpr
      exact htt.trans (by nlinarith only [mul_le_mul_of_nonneg_right hr1 (sq_nonneg r)])
    rw [min_eq_right htr]
    have he : 1/((n:ℝ)*α)+α*L=(1+L/r^2)/r^2 := by
      rw [←hr6]
      change 1/(r^6*(1/r^4))+(1/r^4)*L=(1+L/r^2)/r^2
      field_simp
    rw [he]
    apply (min_le_right _ _).trans
    rw [show 2*r*(t/r^3)=2*t/r^2 by field_simp]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hh : L/r^2≤t := by
      rw [div_le_iff₀ (by positivity),←ht2]
      simpa only [pow_two] using mul_le_mul_of_nonneg_left htt ht.le
    linarith only [hh,ht1]
  · have htt : r^2≤t := by
      have hh := sqrt_le_sqrt (le_of_not_ge hLsmall)
      have he : sqrt (r^4)=r^2 := by
        rw [show r^4=(r^2)^2 by ring,sqrt_sq (sq_nonneg _)]
      rwa [he] at hh
    have hratio : 1/r≤t/r^3 := by
      calc
        1/r=r^2/r^3 := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right htt (by positivity)
    have hmin : 1/r≤min 1 (t/r^3) := le_min ((div_le_one hr).mpr hr1) hratio
    apply (min_le_left _ _).trans
    have hh := mul_le_mul_of_nonneg_left hmin (show 0≤2*r by positivity)
    rw [show 2*r*(1/r)=2 by field_simp] at hh
    linarith

theorem log_four_bounds : 1≤log (4:ℝ) ∧ log (4:ℝ)≤3 := by
  have h2 := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
  have h4 : log (4:ℝ)=2*log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  constructor
  · rw [h4];norm_num at h2;linarith
  · linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

theorem log_rpow_eventually : ∀ᶠ n : ℕ in atTop,log (n:ℝ)≤(n:ℝ)^(2/3:ℝ) := by
  have ht := ((isLittleO_log_rpow_atTop (r:=(2/3:ℝ)) (by norm_num)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1),eventually_ge_atTop (1:ℕ)] with n hn hn'
  have h : 0<(n:ℝ)^(2/3:ℝ) := rpow_pos_of_pos (Nat.cast_pos.mpr hn') _
  exact le_of_lt (by simpa only [one_mul] using (div_lt_iff₀ h).mp hn)

theorem root_order {a b : ℝ} (_ha : 0≤a) (hb : 0≤b) (h : a^4≤b^4) : a≤b := by
  by_contra! hc
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ hc hb (by decide : 4≠0))

theorem grid_size {n k : ℕ} (hn : 0<n) (hk : (k:ℝ)≤(n:ℝ)^(2/3:ℝ)) :
    k≤n ∧ ((k:ℝ)^(1/4:ℝ))^3≤sqrt n := by
  have hn₁ : (1:ℝ)≤n := by exact_mod_cast hn
  have hn' : 0≤(n:ℝ) := by positivity
  refine ⟨?_,?_⟩
  · have hh : (k:ℝ)≤(n:ℝ) := hk.trans ((rpow_le_rpow_of_exponent_le hn₁
      (by norm_num : (2/3:ℝ)≤1)).trans_eq (rpow_one _))
    exact_mod_cast hh
  · let q := (k:ℝ)^(1/4:ℝ)
    let r := root6 (n:ℝ)
    have hq : q^4=k := fourth_power (by positivity)
    have hr : r^4=(n:ℝ)^(2/3:ℝ) := (root6_twothirds hn').symm
    have hqr : q≤r := root_order (by dsimp [q];positivity) (by dsimp [r,root6];positivity)
      (by rw [hq,hr]; exact hk)
    rw [root6_sqrt hn']
    exact pow_le_pow_left₀ (by dsimp [q];positivity) hqr 3

theorem polynomial_grid {n : ℕ} (hn : 16≤n) (hlog : 24≤log (n:ℝ))
    (hsize : log (n:ℝ)≤(n:ℝ)^(2/3:ℝ)) :
    ∃ k : ℕ, k=⌊log ((n:ℝ)/4)/log 4⌋₊ ∧ 1≤k ∧ k≤n ∧
      ((k:ℝ)^(1/4:ℝ))^3≤sqrt n ∧ (1/16:ℝ)∈polynomialRange n ∧
      (1/4:ℝ)^k/4∈polynomialRange n ∧
      (log (n:ℝ))^(1/4:ℝ)≤2*(k:ℝ)^(1/4:ℝ) := by
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have h4 : 0<log (4:ℝ) := by linarith only [log_four_bounds.1]
  let x := log ((n:ℝ)/4)/log 4
  let k := ⌊x⌋₊
  have hx : x=(log (n:ℝ)-log 4)/log 4 := by dsimp [x];rw [log_div hn'.ne' (by norm_num)]
  have hx1 : 1≤x := by rw [hx,le_div_iff₀ h4];linarith only [hlog,log_four_bounds.2]
  have hk : 1≤k := (Nat.one_le_floor_iff _).mpr hx1
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hfloor := Nat.floor_le (show 0≤x by linarith)
  have hfloor' := Nat.lt_floor_add_one x
  change (k:ℝ)≤x at hfloor
  change x<(k:ℝ)+1 at hfloor'
  have hki : (k:ℝ)≤log (n:ℝ) := by
    apply hfloor.trans
    rw [hx,div_le_iff₀ h4]
    nlinarith only [h4,mul_le_mul_of_nonneg_right log_four_bounds.1 (show 0≤log (n:ℝ) by linarith)]
  obtain ⟨hkn,hkr⟩ := grid_size (by omega) (hki.trans hsize)
  have hlogupper : ((k:ℝ)+1)*log 4≤log (n:ℝ) := by
    rw [hx,le_div_iff₀ h4] at hfloor
    linarith only [hfloor]
  have hpow : (4:ℝ)^(k+1)≤n := by
    apply (log_le_log_iff (by positivity) hn').mp
    rw [log_pow,Nat.cast_succ]
    exact hlogupper
  have hδ : (1/(n:ℝ))≤(1/4:ℝ)^k/4 := by
    rw [show (1/4:ℝ)^k/4=1/(4:ℝ)^(k+1) by
      rw [pow_succ,div_pow];simp only [one_pow];field_simp]
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hδ' : (1/4:ℝ)^k/4≤1/8 := by
    have hq : (1/4:ℝ)^k≤1/4 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1) hk
    linarith only [hq]
  have hloglower : log (n:ℝ)≤16*(k:ℝ) := by
    rw [hx,div_lt_iff₀ h4] at hfloor'
    have hmul := mul_le_mul_of_nonneg_left log_four_bounds.2 (show 0≤(k:ℝ)+1 by positivity)
    nlinarith only [hfloor',hmul,log_four_bounds.2,hk']
  have hroots : (log (n:ℝ))^(1/4:ℝ)≤2*(k:ℝ)^(1/4:ℝ) := by
    apply root_order (by positivity) (by positivity)
    rw [fourth_power (by linarith : 0≤log (n:ℝ)),mul_pow,fourth_power (Nat.cast_nonneg k)]
    norm_num
    exact hloglower
  exact ⟨k,rfl,hk,hkn,hkr,⟨one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn),by norm_num⟩,
    ⟨hδ,hδ'⟩,hroots⟩

theorem full_grid {n : ℕ} (hn : 16≤n) :
    ∃ k : ℕ, k=⌊(n:ℝ)^(2/3:ℝ)⌋₊ ∧ 1≤k ∧ k≤n ∧
      ((k:ℝ)^(1/4:ℝ))^3≤sqrt n ∧ (1/16:ℝ)∈fullRange ∧
      (1/4:ℝ)^k/4∈fullRange ∧ root6 (n:ℝ)≤2*(k:ℝ)^(1/4:ℝ) := by
  have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  let x := (n:ℝ)^(2/3:ℝ)
  let k := ⌊x⌋₊
  have hx1 : 1≤x := one_le_rpow (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
  have hk : 1≤k := (Nat.one_le_floor_iff _).mpr hx1
  have hk' : (1:ℝ)≤k := by exact_mod_cast hk
  have hf : (k:ℝ)≤x := Nat.floor_le (by linarith)
  have hf' : x<(k:ℝ)+1 := Nat.lt_floor_add_one _
  obtain ⟨hkn,hkr⟩ := grid_size (by omega) hf
  have hroots : root6 (n:ℝ)≤2*(k:ℝ)^(1/4:ℝ) := by
    apply root_order (rpow_nonneg hn'.le _) (by positivity)
    change (root6 (n:ℝ))^4≤(2*(k:ℝ)^(1/4:ℝ))^4
    rw [←root6_twothirds hn'.le,mul_pow,fourth_power (Nat.cast_nonneg k)]
    change x≤2^4*(k:ℝ)
    linarith only [hf',hk']
  have hδ' : (1/4:ℝ)^k/4≤1/8 := by
    have hq : (1/4:ℝ)^k≤1/4 := by
      simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1) hk
    linarith only [hq]
  exact ⟨k,rfl,hk,hkn,hkr,⟨by norm_num,by norm_num⟩,⟨by positivity,hδ'⟩,hroots⟩

end LastIterate.ConstantConfidence
