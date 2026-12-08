module
public import LastIterate.Panel.Interchange

/-! Indicator sum rule in the exact boundary case needed in the
manuscript. Separate the open global epigraph from the graph of the
constrained supporting plane. No ambient interior of H is assumed. -/
public section
namespace LastIterate.Panel
open Set Filter
open scoped Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem support_normal_decomposition {H : Set E} (hH : Convex ℝ H) {F : E → ℝ}
    (hF : ConvexOn ℝ univ F) (hc : Continuous F) {a s : E} (ha : a ∈ H)
    (hs : RelativeSupport H F a s) :
    ∃ g n : E, s = g+n ∧ RelativeSupport univ F a g ∧ (∀ w ∈ H, ⟪n,w-a⟫ ≤ 0) := by
  let A : Set (E × ℝ) := {q | F q.1 < q.2}
  let B : Set (E × ℝ) := {q | q.1 ∈ H ∧ q.2 = F a + ⟪s,q.1-a⟫}
  have hA : Convex ℝ A := by simpa only [Set.mem_univ,true_and] using hF.convex_strict_epigraph
  have hB : Convex ℝ B := by
    rintro ⟨x,r⟩ ⟨hx,hr⟩ ⟨y,t⟩ ⟨hy,ht⟩ c d h1 h2 hsum
    refine ⟨hH hx hy h1 h2 hsum,?_⟩
    change c*r+d*t = F a + ⟪s,c • x + d • y - a⟫
    change r = F a + ⟪s,x-a⟫ at hr
    change t = F a + ⟪s,y-a⟫ at ht
    simp only [hr,ht,inner_sub_right,inner_add_right,real_inner_smul_right]
    nlinarith only [congrArg (fun k : ℝ ↦ k*F a) hsum,congrArg (fun k : ℝ ↦ k*⟪s,a⟫) hsum]
  have hdis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro ⟨w,r⟩ h ⟨hw,hr⟩
    exact (hs w hw).not_gt (hr ▸ h : F w < F a + ⟪s,w-a⟫)
  obtain ⟨L,b,hL,hU⟩ := geometric_hahn_banach_open hA (isOpen_lt (hc.comp continuous_fst) continuous_snd) hB hdis
  let M := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let k := -L (0,1)
  have form (w : E) (r : ℝ) : L (w,r) = M w - k*r := by
    have e : (w,r) = (w,0) + r • ((0,1):E × ℝ) := by simp
    rw [e,map_add,map_smul]
    change M w + r * L (0,1) = M w - (-L (0,1))*r
    ring
  have hlow (w : E) : M w-k*F w ≤ b := by
    have ht : Tendsto (fun i : ℕ ↦ 1/((i:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := (tendsto_const_nhds (x:=M w)).sub
      (((tendsto_const_nhds (x:=F w)).add ht).const_mul k)
    apply le_of_tendsto (by simpa only [add_zero] using hlim)
    apply Filter.Eventually.of_forall
    intro i
    rw [← form]
    exact (hL _ (show (w,F w + 1/((i:ℝ)+1)) ∈ A by change F w < _; have := Nat.one_div_pos_of_nat (n:=i) (α:=ℝ); linarith)).le
  have hu (w : E) (hw : w ∈ H) : b ≤ M w - k*(F a + ⟪s,w-a⟫) := by
    rw [← form]
    exact hU _ ⟨hw,rfl⟩
  have heqa : b = M a - k*F a := le_antisymm (by simpa using hu a ha) (hlow a)
  have hkp : 0 < k := by
    have h := hL _ (show (a,F a+1) ∈ A by change F a < F a + 1; linarith)
    rw [form,heqa] at h
    linarith
  let g := (InnerProductSpace.toDual ℝ E).symm ((k⁻¹) • M)
  have hgg (w : E) : ⟪g,w-a⟫*k = M w-M a := by
    change ⟪(InnerProductSpace.toDual ℝ E).symm (k⁻¹ • M),w-a⟫*k = _
    rw [InnerProductSpace.toDual_symm_apply]
    change (k⁻¹*M (w-a))*k = _
    rw [map_sub]
    field_simp [hkp.ne']
  refine ⟨g,s-g,by abel,?_,?_⟩
  · intro w _
    have h := hlow w
    rw [heqa] at h
    apply (mul_le_mul_iff_of_pos_right hkp).mp
    nlinarith only [h,hgg w]
  · intro w hw
    have h := hu w hw
    rw [heqa] at h
    rw [inner_sub_left,sub_nonpos]
    apply (mul_le_mul_iff_of_pos_right hkp).mp
    nlinarith only [h,hgg w]

end LastIterate.Panel
