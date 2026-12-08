module
public import LastIterate.Spectral.OneRecord
/-! One interval has only one entry charge; keeping that coefficient
separate gives the horizon profile instead of the coarser d²/log(ed). -/
public section
namespace LastIterate.Spectral
open Real Refinement

theorem one_profile {d : ℕ} (hd : 0<d) {T K L : ℝ} (hw : 2≤T/d) (hK : 0≤K) (hL : 0≤L) :
    let R := gridRatio (T/d)
    let cap := ⌊1+T/(2*log R)⌋₊
    preBound d R 1 cap K L ≤ (24000*energyFactor 1 K L)*(1+profile d T) := by
  intro R cap
  let N := gridCount d T
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hd₀ := zero_lt_one.trans_le hd'
  have ht : 0≤T := nonneg_of_mul_nonneg_left (by have h := (le_div_iff₀ hd₀).mp hw; linarith : 0≤T*1) zero_lt_one
  have hrr : 2≤(R:ℝ) := by exact_mod_cast (le_max_left 2 _ : 2≤R)
  have hr := (by norm_num : (1:ℝ)<2).trans_le hrr
  have hln := log_pos hr
  have hn : 0≤N := by change 0≤1+T/(2*log R); positivity
  have hcap : (cap:ℝ)≤N := Nat.floor_le hn
  let a := 8*sqrt (max 1 L)
  let b := discardFactor L+(162+800*(81+13*K))
  let m := 162+1000*(81+13*K)
  let c := 2*sqrt (2*m)
  let E := energyFactor 1 K L
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 0≤b := by dsimp [b,discardFactor]; positivity
  have hm : 0≤m := by dsimp [m]; positivity
  have hc : 0≤c := by dsimp [c]; positivity
  have he : E=a+b+c := by dsimp [E,energyFactor,a,b,c,m]; rw [mul_one]
  have hea : a≤E := by rw [he]; linarith only [hb,hc]
  have heb : b≤E := by rw [he]; linarith only [ha,hc]
  have hec : c≤E := by rw [he]; linarith only [ha,hb]
  have hlog : 0≤log (2*(R:ℝ)) := log_nonneg (by linarith)
  have hmajor : log (2*(R:ℝ))≤(R:ℝ)^2 := by nlinarith only [log_le_sub_one_of_pos (by positivity : 0<2*(R:ℝ)),sq_nonneg ((R:ℝ)-1)]
  have hq : 0≤discardFactor L := by dsimp [discardFactor]; positivity
  have hdi := (div_le_iff₀ (by positivity : 0<(R:ℝ)^2)).mpr (mul_le_mul_of_nonneg_left hmajor hq)
  have h₁ : (discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2)*cap+(162+800*(81+13*K))*cap ≤ E*N := by
    refine le_trans ?_ (mul_le_mul heb hcap (Nat.cast_nonneg _) (ha.trans hea))
    exact (add_le_add (mul_le_mul_of_nonneg_right hdi (Nat.cast_nonneg cap)) (le_refl ((162+800*(81+13*K))*cap))).trans_eq (by dsimp [b]; ring)
  let M (x : ℝ) := x*d*log (1+x/d)
  have hln' x (hx : 0≤x) : 0≤log (1+x/d) := log_nonneg (by linarith [div_nonneg hx hd₀.le])
  have hm₁ : 0≤M cap := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd₀.le) (hln' _ (Nat.cast_nonneg _))
  have hm₂ : 0≤M N := mul_nonneg (mul_nonneg hn hd₀.le) (hln' _ hn)
  have hmono : M cap≤M N := by
    dsimp [M]; apply mul_le_mul (mul_le_mul_of_nonneg_right hcap hd₀.le) _ (hln' _ (Nat.cast_nonneg _)) (mul_nonneg hn hd₀.le)
    apply log_le_log (by positivity); gcongr
  have herr : 2*R*sqrt ((2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*(m*cap)) ≤ E*((R:ℝ)^2*sqrt (M N)) := by
    rw [show (2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*(m*cap)=(2*m)*((R:ℝ)^2*M cap) by dsimp [M]; ring,
      sqrt_mul (by positivity),sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
    calc
      _ = c*((R:ℝ)^2*sqrt (M cap)) := by dsimp [c]; ring
      _ ≤ _ := mul_le_mul hec (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hmono) (sq_nonneg _)) (by positivity) (ha.trans hea)
  have hbound : preBound d R 1 cap K L≤E*gridCost d R N := by
    dsimp only [preBound,gridCost]; push_cast; rw [mul_one]
    have hh := mul_le_mul_of_nonneg_right hea hlog
    change 8*log (2*(R:ℝ))*sqrt (max 1 L)+_+_+_ ≤ E*(log (2*(R:ℝ))+N+(R:ℝ)^2*sqrt (M N))
    change 2*R*sqrt ((2*d*log (1+(cap:ℝ)/d))*(R:ℝ)^2*((162+1000*(81+13*K))*cap))≤_ at herr
    dsimp only [a] at hh; linarith only [hh,h₁,herr]
  exact hbound.trans ((mul_le_mul_of_nonneg_left (grid_calibration hd' hw).2.2.2 (ha.trans hea)).trans_eq (by ring))
end LastIterate.Spectral
