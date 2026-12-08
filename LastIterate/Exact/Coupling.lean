module
public import LastIterate.Exact.EnvelopeRisk
public import Mathlib.MeasureTheory.Constructions.Pi

/-! The paths agree up to the one replaced coordinate. Afterwards firm
nonexpansiveness controls both the disagreement and its squared changes. -/
@[expose] public section
namespace LastIterate.Exact.EnvelopeData
open Set Real MeasureTheory Finset
open scoped RealInnerProductSpace BigOperators
noncomputable section
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Z] {H : Set E}
    {μ : Measure Z} {loss : E → Z → ℝ} {G η : ℝ} {n : ℕ}
variable (P : EnvelopeData H μ loss G) (hη : 0<η)

def update (w : H) (z : Z) : H := ⟨(P.obj z).prox η hη w,((P.obj z).prox_spec hη w).1⟩
theorem update_joint : Measurable (fun q : H × Z ↦ P.update hη q.1 q.2) := by
  apply Measurable.subtype_mk
  have hm : Measurable (fun q : H × Z ↦ P.gr hη q.1 q.2) := (P.gr_joint hη).comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have he (q : H × Z) : (P.update hη q.1 q.2:E)=(q.1:E)-η • P.gr hη q.1 q.2 := (grad_step ..).symm
  change Measurable (fun q : H × Z ↦ (P.update hη q.1 q.2:E))
  simp_rw [he]
  exact (measurable_subtype_coe.comp measurable_fst).sub (hm.const_smul η)

def walk (w : H) (z : Fin n → Z) : ℕ → H
  | 0 => w
  | t+1 => if ht : t<n then P.update hη (walk w z t) (z ⟨t,ht⟩) else walk w z t
omit [BorelSpace E] in
theorem walk_step (w : H) (z : Fin n → Z) (i : Fin n) :
    P.walk hη w z (i.val+1)=P.update hη (P.walk hη w z i.val) (z i) := by simp [walk,i.isLt]
theorem walk_measurable (w : H) (t : ℕ) : Measurable (fun z : Fin n → Z ↦ P.walk hη w z t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    by_cases ht : t<n
    · simp only [walk,dite_eq_left ht]; exact (P.update_joint hη).comp (ih.prodMk (measurable_pi_apply _))
    · simpa only [walk,dite_eq_right ht] using ih

omit [BorelSpace E] in
theorem walk_radius (w : H) (z : Fin n → Z) (t : ℕ) :
    ‖(P.walk hη w z t:E)-w‖≤t*(η*G) := by
  induction t with
  | zero => simp [walk]
  | succ t ih =>
    by_cases ht : t<n
    · rw [P.walk_step hη w z ⟨t,ht⟩,Nat.cast_succ,add_mul,one_mul]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (P.walk hη w z t:E) _).trans
      have h := P.displacement hη (P.walk hη w z t).2 (z ⟨t,ht⟩)
      rw [norm_sub_rev] at h
      simpa only [update,add_comm] using add_le_add h ih
    · simp only [walk,dite_eq_right ht,Nat.cast_succ,add_mul,one_mul]
      linarith only [ih,mul_nonneg hη.le P.bound_nonneg]

def discrepancy (w : H) (z z' : Fin n → Z) (t : ℕ) : E :=
  (P.walk hη w z t:E)-(P.walk hη w z' t:E)

omit [BorelSpace E] in
theorem coupling (w : H) (z z' : Fin n → Z) (i : Fin n) (hs : ∀ j≠i,z j=z' j) :
    let e := P.discrepancy hη w z z'
    (∀ t ≤ i.val,e t=0) ∧ ‖e (i.val+1)‖≤2*η*G ∧
    (∀ t, i.val<t → t<n → ‖e (t+1)‖^2+‖e (t+1)-e t‖^2≤‖e t‖^2) ∧
    (‖e n‖^2+∑ t∈Ico (i.val+1) n,‖e (t+1)-e t‖^2≤4*η^2*G^2) ∧
    (∀ a,|loss (P.walk hη w z n) a-loss (P.walk hη w z' n) a|≤2*η*G^2) := by
  let e := P.discrepancy hη w z z'
  have hb : ∀ t ≤ i.val,P.walk hη w z t=P.walk hη w z' t := by
    intro t
    induction t with
    | zero => exact fun _ ↦ rfl
    | succ t ih =>
      intro ht; let j : Fin n := ⟨t,by omega⟩
      rw [P.walk_step hη w z j,P.walk_step hη w z' j,ih (by omega),hs j (by
        intro he; have hv := congrArg Fin.val he; change t=i.val at hv; omega)]
  have hi : ‖e (i.val+1)‖≤2*η*G := by
    dsimp [e,discrepancy]
    rw [P.walk_step hη w z i,P.walk_step hη w z' i,hb i.val le_rfl]
    let x := P.walk hη w z' i.val
    apply (norm_sub_le_norm_sub_add_norm_sub _ (x:E) _).trans
    have h := P.displacement hη x.2 (z i)
    rw [norm_sub_rev] at h
    change ‖(P.obj (z i)).prox η hη x-x‖+‖(x:E)-(P.obj (z' i)).prox η hη x‖≤_
    linarith only [h,P.displacement hη x.2 (z' i)]
  have hfirm (t : ℕ) (ht : i.val<t) (htn : t<n) : ‖e (t+1)‖^2+‖e (t+1)-e t‖^2≤‖e t‖^2 := by
    let j : Fin n := ⟨t,htn⟩
    let x := P.walk hη w z t
    let y := P.walk hη w z' t
    let T := (P.obj (z j)).prox η hη
    have he : e (t+1)=T x-T y := by
      dsimp only [e,discrepancy]; rw [P.walk_step hη w z j,P.walk_step hη w z' j,← hs j (by
        intro h; have hv := congrArg Fin.val h; change t=i.val at hv; omega)]; rfl
    let o := P.obj (z j)
    have h := (o.prox_spec hη x).firm_squared (o.prox_spec hη y) hη o.convex
    rw [he]; change ‖T x-T y‖^2+‖T x-T y-((x:E)-y)‖^2≤_
    rw [show T x-T y-((x:E)-y)= -(((x:E)-T x)-((y:E)-T y)) by abel,norm_neg]; exact h
  have hsum (k : ℕ) (hk : i.val+1≤k) (hkn : k≤n) :
      ‖e k‖^2+∑ t∈Ico (i.val+1) k,‖e (t+1)-e t‖^2≤‖e (i.val+1)‖^2 := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk]
      linarith only [ih (by omega),hfirm k (by omega) (by omega)]
  have he2 := (hsum n i.isLt le_rfl).trans (pow_le_pow_left₀ (norm_nonneg _) hi 2)
  have he2' : ‖e n‖^2+∑ t∈Ico (i.val+1) n,‖e (t+1)-e t‖^2≤4*η^2*G^2 := by linarith only [he2]
  have hnon := sum_nonneg (s:=Ico (i.val+1) n) (fun t _ ↦ sq_nonneg ‖e (t+1)-e t‖)
  have hend : ‖e n‖≤2*η*G := by nlinarith only [he2',hnon,mul_nonneg hη.le P.bound_nonneg,norm_nonneg (e n)]
  refine ⟨fun t ht ↦ by simp only [discrepancy,hb t ht,sub_self],hi,hfirm,he2',fun a ↦ ?_⟩
  exact (P.data.sample_lipschitz _ (P.walk hη w z n).2 _ (P.walk hη w z' n).2 a).trans
    ((mul_le_mul_of_nonneg_left hend P.bound_nonneg).trans_eq (by ring))

end
end LastIterate.Exact.EnvelopeData
