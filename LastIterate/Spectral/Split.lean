module
public import LastIterate.Spectral.Preliminary
public import LastIterate.Spectral.Transfer
/-! The actual geometric cut j=floor(k exp(-B)), including the
harmonic amount on the initial segment and the small-log branch. -/
public section
namespace LastIterate.Spectral
open Real Refinement
@[expose] noncomputable def splitB : ℝ := 4*preConstant*transferC+4
@[expose] noncomputable def cutConstant : ℝ := 10+4*(splitB+3+preConstant)
@[expose] noncomputable def splitIndex (k : ℕ) : ℕ := ⌊(k:ℝ)*exp (-splitB)⌋₊
theorem splitB_spec : 4≤splitB ∧ 2*preConstant*transferC+2<splitB := by
  have hp := pre_constant_parts.2.2.2
  dsimp [splitB,transferC];constructor <;> linarith only [hp]
theorem cut_pos : 0<cutConstant := by
  dsimp [cutConstant]; linarith only [splitB_spec.1,pre_constant_parts.2.2.2]
theorem split_geometry {k l : ℕ} (hl : 0<l) (hk : 4*exp splitB*l≤(k:ℝ)) :
    let j := splitIndex k
    2*l≤j ∧ j<k ∧ splitB≤harm j (k-j) ∧ harm j (k-j)≤splitB+3 ∧ 2≤log ((k:ℝ)/l) := by
  intro j
  let b := exp splitB
  have hb : 0<b := exp_pos _
  have hb₁ : 1<b := one_lt_exp_iff.mpr (by linarith only [splitB_spec.1])
  have hl' : 0<(l:ℝ) := Nat.cast_pos.mpr hl
  have hl₁ : (1:ℝ)≤l := Nat.one_le_cast.mpr hl
  have he : j=⌊(k:ℝ)/b⌋₊ := by change ⌊(k:ℝ)*exp (-splitB)⌋₊=_;rw [exp_neg,div_eq_mul_inv]
  have hk' : (4:ℝ)*l≤k/b := (le_div_iff₀ hb).mpr (by dsimp [b];linarith only [hk])
  have hk₀ : 0<(k:ℝ) := lt_of_lt_of_le (by positivity : 0<4*exp splitB*l) hk
  have hj : 2*l≤j := he ▸ Nat.le_floor (by push_cast;linarith only [hk',hl'.le])
  have hj₀ : 0<(j:ℝ) := Nat.cast_pos.mpr (by omega)
  have hj₁ : (1:ℝ)≤j := Nat.one_le_cast.mpr (by omega)
  have hfloor : (j:ℝ)≤k/b := he ▸ Nat.floor_le (by positivity)
  have hhi : (k:ℝ)/b<j+1 := he ▸ Nat.lt_floor_add_one _
  have hjk : j<k := by exact_mod_cast hfloor.trans_lt (div_lt_self hk₀ hb₁)
  have hlow : b≤(k:ℝ)/j := (le_div_iff₀ hj₀).mpr (by linarith only [(le_div_iff₀ hb).mp hfloor])
  have hup : (k:ℝ)/j≤2*b := (div_le_iff₀ hj₀).mpr (by
    nlinarith only [(div_lt_iff₀ hb).mp hhi,mul_le_mul_of_nonneg_right hj₁ hb.le])
  have hlog₀ : splitB≤log ((k:ℝ)/j) := (log_exp _).symm.le.trans (log_le_log hb hlow)
  have hlog₁ : log ((k:ℝ)/j)≤splitB+1 := by
    have hbnd := log_le_log (div_pos hk₀ hj₀) hup
    rw [log_mul (by norm_num) hb.ne',show log b=splitB from log_exp _] at hbnd
    linarith only [hbnd,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hsum := harm_bounds (show 0<j by omega) (k-j)
  rw [show (j:ℝ)+(k-j:ℕ)=k by exact_mod_cast (show j+(k-j)=k by omega)] at hsum
  have hlowT : b≤(k:ℝ)/l := (le_div_iff₀ hl').mpr (by dsimp [b];nlinarith only [hk,mul_nonneg hb.le hl'.le])
  refine ⟨hj,hjk,hlog₀.trans hsum.1,?_,(show 2≤splitB by linarith only [splitB_spec.1]).trans ((log_exp _).symm.le.trans (log_le_log hb hlowT))⟩
  linarith only [hsum.2.2,hlog₁,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hj₁,one_div_nonneg.mpr hk₀.le]

theorem short_span {k l d : ℕ} (hd : 0<d) (hl : 0<l) (hlk : l≤k) (hk : (k:ℝ)<4*exp splitB*l) :
    log ((k:ℝ)/l)≤cutConstant*profile d (log ((k:ℝ)/l)) := by
  have hl' : 0<(l:ℝ) := Nat.cast_pos.mpr hl
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  let T := log ((k:ℝ)/l)
  have hT : 0≤T := log_nonneg ((one_le_div hl').mpr (Nat.cast_le.mpr hlk))
  have hx := log_le_log (div_pos (Nat.cast_pos.mpr (hl.trans_le hlk)) hl') ((div_lt_iff₀ hl').mpr hk).le
  rw [log_mul (by norm_num) (exp_ne_zero _),log_exp] at hx
  have ht : T≤splitB+3 := by dsimp [T];linarith only [hx,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hsmall := small_profile hd' hT ((div_le_self hT (Nat.one_le_cast.mpr hd)).trans ht)
  exact hsmall.trans (mul_le_mul_of_nonneg_right (by unfold cutConstant;linarith only [exp_one_lt_three.le,splitB_spec.1,pre_constant_parts.2.2.2]) (profile_pos_le hd' hT).1)

theorem large_span {d : ℕ} (hd : 0<d) {T : ℝ} (ht : 2≤T) : 1≤3*profile d T := by
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hp := small_profile hd' (by norm_num : (0:ℝ)≤2) (div_le_self (by norm_num : (0:ℝ)≤2) (Nat.one_le_cast.mpr hd))
  have h3 := mul_le_mul_of_nonneg_right (show exp 1+2≤5 by linarith only [exp_one_lt_three.le]) (profile_pos_le hd' (by norm_num : (0:ℝ)≤2)).1
  have hmon := profile_mono hd' (by norm_num : (0:ℝ)≤2) ht
  linarith only [hp,h3,hmon]
end LastIterate.Spectral
