module
public import LastIterate.Cross.Dates

/-! The comparison endpoints in the expectation proof are true powers of two.
The cost up to the first endpoint J depends only on log(1+L), not on the
number r of sign blocks. -/
@[expose] public section
namespace LastIterate.Refined
open Cross Real

def dyad (n : ℕ) : ℕ := if n=0 then 0 else 2^n.log2
noncomputable def upperLag (N : ℕ) (L : ℝ) := dyad (largeLag N L)
def lowerLag (J Q r : ℕ) := dyad (smallLag J Q r)

theorem dyad_spec {n : ℕ} (hn : 0<n) :
    0<dyad n ∧ dyad n≤n ∧ n<2*dyad n ∧ dyad n=2^n.log2 := by
  simp only [dyad,hn.ne',ite_false]
  refine ⟨by positivity,Nat.log2_self_le hn.ne',?_,True.intro⟩
  simpa [pow_succ,mul_comm] using (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self n.log2)

theorem dyadic_room {n Q r N : ℕ} {L : ℝ} (hQ : 1≤Q) (hL : 1≤L)
    (hk : cutoff n Q r L<n) (hN : cutoff n Q r L≤N) :
    let J := upperLag N L
    let t := lowerLag J Q r
    0<t ∧ 2*t*Q^(r-1)≤J ∧ J≤largeLag N L ∧ 2*J≤N ∧
      J≤span Q r*t ∧ log ((N:ℝ)/J)≤log 4+6*log (1+L) ∧
      (∃ b,J=2^b) ∧ ∃ b,t=2^b := by
  intro J t
  let Λ := span Q r
  let B := 2*Q^(r-1)
  let D := (1+L)^6
  let U := largeLag N L
  have hB : 0<B := Nat.mul_pos (by decide) (pow_pos hQ _)
  have hBL : 4*B≤Λ := by
    have := Nat.pow_le_pow_right hQ (show r-1≤r+1 by omega)
    dsimp [B,Λ,span];omega
  have hs : 1≤Λ := by omega
  have hsr : (1:ℝ)≤Λ := Nat.one_le_cast.mpr hs
  have hb : 1≤1+L := by linarith
  have hd : 0<D := by dsimp [D];positivity
  have hN' : 100*(Λ:ℝ)^2*(1+L)^7≤N := by
    apply (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
    dsimp only [cutoff] at hk hN
    dsimp only [Λ]
    omega
  have hscale : (Λ:ℝ)≤(N:ℝ)/D := by
    apply (le_div_iff₀ hd).mpr
    rw [pow_succ] at hN'
    change 100*(Λ:ℝ)^2*(D*(1+L))≤N at hN'
    have h₁ : (Λ:ℝ)≤100*(Λ:ℝ)^2 := by nlinarith only [hsr,sq_nonneg ((Λ:ℝ)-1)]
    have h₂ := mul_le_mul_of_nonneg_right h₁ hd.le
    have h₃ : 100*(Λ:ℝ)^2*D ≤ 100*(Λ:ℝ)^2*D*(1+L) := le_mul_of_one_le_right (by positivity) hb
    linarith only [hN',h₂,h₃]
  have hu : Λ≤U := Nat.le_floor hscale
  obtain ⟨hj, hjU, hUj, ej⟩ := dyad_spec (show 0<U by omega)
  change 0<J at hj
  change J≤U at hjU
  change U<2*J at hUj
  have hfloor := Nat.lt_floor_add_one ((N:ℝ)/D)
  change (N:ℝ)/D<(U:ℝ)+1 at hfloor
  have hB' : B≤J := by omega
  have ht' : 0<smallLag J Q r := Nat.div_pos hB' hB
  obtain ⟨ht,htt,hTt,et⟩ := dyad_spec ht'
  change t≤smallLag J Q r at htt
  have hlo : 2*t*Q^(r-1)≤J := by
    have hh := (Nat.mul_le_mul_right B htt).trans (Nat.div_mul_le_self J B)
    simpa only [B,mul_comm,mul_assoc,mul_left_comm] using hh
  have hrem : J<(smallLag J Q r+1)*B := by rw [mul_comm];exact Nat.lt_mul_div_succ J hB
  have hspan : J≤Λ*t := by
    change smallLag J Q r<2*t at hTt
    have hh := Nat.mul_le_mul_right B (show smallLag J Q r+1≤2*t by omega)
    have hh' := Nat.mul_le_mul_right t hBL
    nlinarith only [hrem,hh,hh',Nat.zero_le (B*t)]
  have h2 := (date_room hQ hL hk hN).2.2.1
  have hjn : 2*J≤N := (Nat.mul_le_mul_left 2 hjU).trans h2
  have hratio : (N:ℝ)/J≤4*D := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hj)).mpr
    have huc : (U:ℝ)+1≤2*J := by exact_mod_cast (show U+1≤2*J by omega)
    have hh := (div_le_iff₀ hd).mp (hfloor.le.trans huc)
    nlinarith only [hh,mul_nonneg hd.le (Nat.cast_nonneg J)]
  have hn : 0<N := by omega
  refine ⟨ht,hlo,hjU,hjn,hspan,(log_le_log (div_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hj)) hratio).trans_eq ?_,
    ⟨_,ej⟩,_,et⟩
  rw [log_mul (by norm_num) hd.ne',show D=(1+L)^6 from rfl,log_pow];norm_num

end LastIterate.Refined
