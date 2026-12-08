module
public import LastIterate.Regression.Experiment

/-! The scalar specialization of ridge empirical least squares on [-1,1].
Deleting one example costs at most its normalized leverage. Summing over
all deletions gives the dimension-one average stability bound. -/
@[expose] public section
namespace LastIterate.Regression.Statistical
open Set MeasureTheory Regression
variable {n : ℕ}

noncomputable def curvature (z : Fin n → Obs) : ℝ := 1+∑ i,(z i).1.val^2
noncomputable def crossSum (z : Fin n → Obs) : ℝ := ∑ i,(z i).1.val*(z i).2.val
noncomputable def ridge (z : Fin n → Obs) : State := clip (crossSum z/curvature z)

theorem curvature_pos (z : Fin n → Obs) : 0<curvature z := by unfold curvature;positivity

theorem ridge_measurable : Measurable (ridge (n := n)) := by
  unfold ridge clip crossSum curvature
  apply Measurable.subtype_mk
  fun_prop

theorem clip_variation (q : ℝ) (v : State) : 0≤((clip q:ℝ)-q)*((v:ℝ)-clip q) := by
  by_cases h : q < -1
  · rw [show (clip q:ℝ) = -1 by simp [clip,min_eq_right (show q≤1 by linarith),max_eq_left h.le]]
    exact mul_nonneg (by linarith) (by linarith only [v.2.1])
  by_cases h' : q≤1
  · rw [clip_of_mem ⟨le_of_not_gt h,h'⟩,sub_self,zero_mul]
  · rw [show (clip q:ℝ)=1 by norm_num [clip,min_eq_left (le_of_not_ge h')]]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith only [v.2.2])

theorem ridge_variation (z : Fin n → Obs) (v : State) :
    0≤(curvature z*(ridge z:ℝ)-crossSum z)*((v:ℝ)-ridge z) := by
  have hv := mul_nonneg (curvature_pos z).le (clip_variation (crossSum z/curvature z) v)
  change 0≤curvature z*(((ridge z:ℝ)-crossSum z/curvature z)*((v:ℝ)-ridge z)) at hv
  have he : curvature z*((ridge z:ℝ)-crossSum z/curvature z)=curvature z*(ridge z:ℝ)-crossSum z := by
    field_simp [(curvature_pos z).ne']
  rwa [← mul_assoc,he] at hv

theorem ridge_min (z : Fin n → Obs) (v : State) :
    (ridge z:ℝ)^2/2+∑ i,loss (ridge z) (z i)≤(v:ℝ)^2/2+∑ i,loss v (z i) := by
  let w := ridge z
  have hquad : (∑ i,loss v (z i))-(∑ i,loss w (z i))=
      ((v:ℝ)^2-(w:ℝ)^2)/2*(∑ i,(z i).1.val^2)-((v:ℝ)-w)*crossSum z := by
    rw [← Finset.sum_sub_distrib,crossSum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro i _;unfold loss;ring
  have hv := ridge_variation z v
  change 0≤(curvature z*(w:ℝ)-crossSum z)*((v:ℝ)-w) at hv
  change (w:ℝ)^2/2+_≤_
  have hc := mul_nonneg (curvature_pos z).le (sq_nonneg ((v:ℝ)-w))
  unfold curvature at hc hv
  linarith only [hv,hc,hquad]

theorem delete_stability (z : Fin (n+1) → Obs) (i : Fin (n+1)) :
    loss (ridge (z ∘ i.succAbove)) (z i)-loss (ridge z) (z i)≤4*(z i).1.val^2/curvature z := by
  let u := ridge (z ∘ i.succAbove)
  let w := ridge z
  let A := curvature z
  let a := (z i).1.val
  let y := (z i).2.val
  have hA : 0<A := curvature_pos _
  have hcur : curvature (z ∘ i.succAbove)=A-a^2 := by
    unfold A curvature a;rw [i.sum_univ_succAbove (fun j ↦ (z j).1.val^2)];dsimp;ring
  have hcross : crossSum (z ∘ i.succAbove)=crossSum z-a*y := by
    unfold crossSum a y;rw [i.sum_univ_succAbove (fun j ↦ (z j).1.val*(z j).2.val)];dsimp;ring
  have hv := ridge_variation (z ∘ i.succAbove) w
  change 0≤(curvature (z ∘ i.succAbove)*(u:ℝ)-crossSum (z ∘ i.succAbove))*((w:ℝ)-u) at hv
  rw [hcur,hcross] at hv
  have hw := ridge_variation z u
  change 0≤(A*(w:ℝ)-crossSum z)*((u:ℝ)-w) at hw
  let t := (u:ℝ)-w
  let g := ((u:ℝ)*a-y)*a
  have hstrong : A*t^2≤g*t := by
    dsimp only [g,t];linarith only [hv,hw]
  have hsup : loss u (z i)-loss w (z i)≤g*t := by
    have hs := support u w (z i)
    change loss u (z i)+g*((w:ℝ)-u)≤loss w (z i) at hs
    dsimp only [t];linarith only [hs]
  have hres : ((u:ℝ)*a-y)^2≤4 := by
    have hh := sq_le_sq.mpr (show |(u:ℝ)*a-y|≤|(2:ℝ)| by simpa using residual u (z i))
    norm_num1 at hh;exact hh
  have hg : g^2≤4*a^2 := by dsimp only [g];rw [mul_pow];gcongr
  apply (le_div_iff₀ hA).mpr
  change (loss u (z i)-loss w (z i))*A≤4*a^2
  nlinarith only [sq_nonneg (g-A*t),mul_le_mul_of_nonneg_left hstrong hA.le,
    mul_le_mul_of_nonneg_right hsup hA.le,hg]

theorem ridge_pseudo_regret (z : Fin (n+1) → Obs) (v : State) :
    (∑ i,loss (ridge (z ∘ i.succAbove)) (z i))-(∑ i,loss v (z i))≤9/2 := by
  have hst := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ delete_stability z i)
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum] at hst
  have hle : 4*(∑ i,(z i).1.val^2)/curvature z≤4 := (div_le_iff₀ (curvature_pos z)).mpr (by unfold curvature;linarith)
  have hv : (v:ℝ)^2≤1 := by
    have h := sq_le_sq.mpr (show |(v:ℝ)|≤|(1:ℝ)| by simpa using abs_le.mpr v.2)
    norm_num1 at h;exact h
  linarith only [hst,hle,ridge_min z v,hv,sq_nonneg (ridge z:ℝ)]

end LastIterate.Regression.Statistical

