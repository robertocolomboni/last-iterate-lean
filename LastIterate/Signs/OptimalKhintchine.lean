module
public import LastIterate.Signs.EvenCube
/-! The numerical value 1/sqrt(2) in the manuscript's parenthesis,
proved here on the actual finite uniform sign cube. -/
@[expose] public section
namespace LastIterate.Signs
open Cube Real
open scoped BigOperators
variable {n : ℕ}
noncomputable def absShift (x : Fin n → ℝ) (t : ℝ) : Observable n := fun s ↦ |signedSum x s+t|
theorem sum_cons (x : Fin (n+1) → ℝ) (b : Bool) (s : Vertex n) :
    signedSum x (Fin.cons b s)=sign b*x 0+signedSum (fun i ↦ x i.succ) s := by
  simp [signedSum,Fin.sum_univ_succ]
theorem absShift_energy (x : Fin n → ℝ) (t : ℝ) : energy (absShift x t)≤∑ i,(x i)^2 := by
  induction n generalizing t with
  | zero => simp [energy]
  | succ n ih =>
    let y : Fin n → ℝ := fun i ↦ x i.succ
    let f := absShift x t
    have side_eq (b : Bool) : side f b=absShift y (t+sign b*x 0) := by
      funext s;dsimp only [side,f,absShift];rw [sum_cons];congr 1;dsimp [y];ring
    have hdiff (s : Vertex n) : (minus (side f true) (side f false) s)^2 ≤ (x 0)^2 := by
      rw [side_eq,side_eq]
      let a := signedSum y s+t+x 0
      let b := signedSum y s+t-x 0
      have hab : a-b=2*x 0 := by dsimp [a,b];ring
      have h₀ := abs_abs_sub_abs_le_abs_sub a b
      rw [hab,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h₀
      have h₁ : |(|a|-|b|)/2|≤|x 0| := by rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)];linarith only [h₀]
      have es : minus (absShift y (t+sign true*x 0)) (absShift y (t+sign false*x 0)) s=(|a|-|b|)/2 := by
        simp only [Cube.minus,absShift,sign,Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul]
        dsimp [a,b];rw [←add_assoc,←add_assoc];rfl
      rw [es,←sq_abs ((|a|-|b|)/2),←sq_abs (x 0)]
      exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    have hm : mean (Cube.sq (minus (side f true) (side f false)))≤(x 0)^2 :=
      (mean_le hdiff).trans_eq (mean_const _)
    change (energy (side f true)+energy (side f false))/2+_≤_
    rw [side_eq,side_eq] at hm
    rw [side_eq,side_eq,Fin.sum_univ_succ];linarith only [hm,ih y (t+sign true*x 0),ih y (t+sign false*x 0)]

theorem l1_khintchine_optimal {n : ℕ} (x : Fin n → ℝ) :
    Real.sqrt (∑ i,(x i)^2)≤sqrt 2*(𝔼 s,|signedSum x s|) := by
  let f := absShift x 0
  have heven : Cube.Even f := by
    intro s;dsimp only [f,absShift,add_zero]
    have he : signedSum x (Cube.flip s)= -signedSum x s := by
      simp only [signedSum,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl;intro i _
      cases h : s i <;> simp [Cube.flip,sign,h]
    simp only [he,add_zero,abs_neg]
  have hm : mean (Cube.sq f)=∑ i,(x i)^2 := by
    simpa only [mean,Cube.sq,f,absShift,add_zero,sq_abs] using sign_second_moment x
  have hv := (parity_energy f).1 heven
  rw [hm] at hv
  have hf : 0≤mean f := mean_nonneg fun _ ↦ abs_nonneg _
  have h2 := absShift_energy x 0
  have hs := sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hq : sqrt (∑ i,(x i)^2) ≤ sqrt 2*mean f := Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (sqrt_nonneg _) hf,by rw [mul_pow,hs];linarith only [hv,h2]⟩
  simpa only [mean,f,absShift,add_zero] using hq

theorem l1_khintchine_two_of_optimal (x : Fin n → ℝ) :
    sqrt (∑ i,x i^2)≤2*(𝔼 s,|signedSum x s|) :=
  (l1_khintchine_optimal x).trans (mul_le_mul_of_nonneg_right
    (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (Finset.expect_nonneg (fun _ _ ↦ abs_nonneg _)))
end LastIterate.Signs
