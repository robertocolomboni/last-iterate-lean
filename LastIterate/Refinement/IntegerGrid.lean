module
public import LastIterate.Refinement.GridGap
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Set Real Finset
open scoped BigOperators Classical
@[expose] def physicalLag (l R i : ℕ) : ℕ := l*(R^2)^i
@[expose] def lastExponent (l k R : ℕ) : ℕ := Nat.log (R^2) (k/l)
@[expose] def integerGrid (l k R : ℕ) : Finset ℕ := (range (lastExponent l k R+1)).image (physicalLag l R)
theorem physicalLag_succ (l R i : ℕ) : physicalLag l R (i+1)=physicalLag l R i*R^2 := by simp [physicalLag,pow_succ,mul_assoc]
theorem physicalLag_pos {l R : ℕ} (hl : 0<l) (hR : 0<R) (i : ℕ) : 0<physicalLag l R i := by unfold physicalLag; positivity
theorem physicalLag_strict {l R : ℕ} (hl : 0<l) (hR : 2≤R) : StrictMono (physicalLag l R) := by
  apply strictMono_nat_of_lt_succ; intro i
  rw [physicalLag_succ]
  simpa using Nat.mul_lt_mul_of_pos_left (show 1<R^2 by nlinarith) (physicalLag_pos hl (show 0<R by omega) i)
theorem grid_extent {l k R : ℕ} (hl : 0<l) (hlk : l≤k) (hR : 2≤R) :
    physicalLag l R (lastExponent l k R)≤k ∧ k<physicalLag l R (lastExponent l k R+1) := by
  have hq : 0<k/l := Nat.div_pos hlk hl
  have h₁ := Nat.pow_log_le_self (R^2) hq.ne'
  have h₂ := Nat.lt_pow_succ_log_self (show 1<R^2 by nlinarith) (k/l)
  change l*(R^2)^(Nat.log (R^2) (k/l))≤k ∧ k<l*(R^2)^(Nat.log (R^2) (k/l)+1)
  constructor
  · exact (Nat.mul_le_mul_left l h₁).trans (by simpa [mul_comm] using Nat.div_mul_le_self k l)
  · exact (Nat.div_lt_iff_lt_mul hl).mp h₂ |>.trans_eq (mul_comm ..)

theorem grid_mem_iff {l k R N : ℕ} :
    N∈integerGrid l k R ↔ ∃ i,i≤lastExponent l k R ∧ physicalLag l R i=N := by
  simp [integerGrid]
theorem integerGrid_bounds {l k R : ℕ} (hl : 0<l) (hlk : l≤k) (hR : 2≤R)
    {N : ℕ} (hN : N∈integerGrid l k R) : l≤N ∧ N≤k := by
  obtain ⟨i,hi,rfl⟩ := grid_mem_iff.mp hN
  have h := (physicalLag_strict hl hR).monotone
  exact ⟨by simpa [physicalLag] using h (Nat.zero_le i),(h hi).trans (grid_extent hl hlk hR).1⟩

theorem integerGrid_separated {l k R : ℕ} (hl : 0<l) (hR : 2≤R) : separated (integerGrid l k R) := by
  intro i hi j hj hij
  obtain ⟨x,_,rfl⟩ := grid_mem_iff.mp hi
  obtain ⟨y,_,rfl⟩ := grid_mem_iff.mp hj
  have hxy : x<y := (physicalLag_strict hl hR).lt_iff_lt.mp hij
  have hh := (physicalLag_strict hl hR).monotone (show x+1≤y by omega)
  rw [physicalLag_succ] at hh
  have hh' : 2*physicalLag l R x≤physicalLag l R x*R^2 := by
    simpa [mul_comm] using Nat.mul_le_mul_left (physicalLag l R x) (by nlinarith : 2≤R^2)
  exact hh'.trans hh

theorem integerGrid_card {l k R : ℕ} (hl : 0<l) (hR : 2≤R) :
    (integerGrid l k R).card=lastExponent l k R+1 := by
  simp [integerGrid,card_image_of_injective _ (physicalLag_strict hl hR).injective]

theorem integerGrid_count {l k R : ℕ} (hl : 0<l) (hlk : l≤k) (hR : 2≤R) :
    ((integerGrid l k R).card:ℝ) ≤ 1+Real.log ((k:ℝ)/l)/(2*Real.log R) := by
  let t := lastExponent l k R
  have h₁ := (grid_extent hl hlk hR).1
  have hr : (1:ℝ)<R := by exact_mod_cast (show 1<R by omega)
  have hp : (0:ℝ)<l := Nat.cast_pos.mpr hl
  have hh : (((R:ℝ)^2)^t)≤(k:ℝ)/l := by
    apply (le_div_iff₀ hp).mpr
    exact_mod_cast (show (R^2)^t*l≤k by simpa [physicalLag,t,mul_comm] using h₁)
  have hlog := log_le_log (by positivity) hh
  rw [log_pow,log_pow] at hlog
  rw [integerGrid_card hl hR,Nat.cast_add,Nat.cast_one]
  have hden : 0<2*Real.log (R:ℝ) := by have := log_pos hr; positivity
  have hh' : (t:ℝ)≤Real.log ((k:ℝ)/l)/(2*Real.log R) := (le_div_iff₀ hden).mpr (by norm_num at hlog; linarith only [hlog])
  linarith only [hh']

/-- The first parameter is the largest grid lag divided by eight, not
that largest lag. Thus the entry gap incurs the factor 8R². -/
theorem integerGrid_entry {l k R : ℕ} (hl : 0<l) (hlk : l≤k) (hR : 2≤R) :
    let M := physicalLag l R (lastExponent l k R)
    M∈integerGrid l k R ∧ (M:ℝ)/8≤k ∧ (k:ℝ)≤(8*(R:ℝ)^2)*((M:ℝ)/8) ∧ (l:ℝ)/8≤l := by
  intro M
  have h := grid_extent hl hlk hR
  rw [physicalLag_succ] at h
  have h1 : (M:ℝ)≤k := by exact_mod_cast h.1
  have h2 : (k:ℝ)<(M:ℝ)*(R:ℝ)^2 := by exact_mod_cast h.2
  exact ⟨grid_mem_iff.mpr ⟨_,le_rfl,rfl⟩,by linarith only [h1,Nat.cast_nonneg k (α:=ℝ)],by linarith only [h2],by linarith [Nat.cast_nonneg l (α:=ℝ)]⟩
end LastIterate.Refinement
