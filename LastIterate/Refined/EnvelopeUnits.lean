module
public import LastIterate.Refinement.IntervalGaps
public import LastIterate.Panel.LocalMotion

/-! Exact changes of units for the constrained Moreau envelope and its
pathwise motion radius. No extra regularity, and no equality of distinct
argmin choices is assumed. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory Real Refinement Panel
variable {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ} {η t : ℝ}

theorem rescale_test (hη : 0<η) (ht : 0<t) (v x : Euc d) :
    scaleRisk η F v + ‖v-η⁻¹ • x‖^2/(2*t) =
      η⁻¹*(F (η • v)+‖η • v-x‖^2/(2*(t*η))) := by
  have he : η • (v-η⁻¹ • x) = η • v-x := by simp [smul_sub,smul_smul,hη.ne']
  rw [← he,norm_smul,Real.norm_of_nonneg hη.le]
  unfold scaleRisk
  field_simp [hη.ne',ht.ne']

theorem rescale_prox (o : ProxObjective H F) (hη : 0<η) (ht : 0<t) (x : Euc d) :
    (scaleObjective o hη).prox t ht (η⁻¹ • x) = η⁻¹ • o.prox (t*η) (mul_pos ht hη) x := by
  let y := o.prox (t*η) (mul_pos ht hη) x
  have hcan := o.prox_spec (mul_pos ht hη) x
  have hy : η • (η⁻¹ • y)=y := by simp [smul_smul,hη.ne']
  apply ((scaleObjective o hη).prox_spec ht (η⁻¹ • x)).unique _ ht (scaleObjective o hη).convex
  refine ⟨by change η • (η⁻¹ • y)∈H;rw [hy];exact hcan.1,isMinOn_iff.mpr ?_⟩
  intro v hv
  change scaleRisk η F (η⁻¹ • y)+_≤scaleRisk η F v+_
  rw [rescale_test hη ht,rescale_test hη ht,hy]
  exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp hcan.2 (η • v) hv) (inv_nonneg.mpr hη.le)

theorem rescale_displacement (o : ProxObjective H F) (hη : 0<η) (ht : 0<t) (x : Euc d) :
    (scaleObjective o hη).proxDisplacement t (η⁻¹ • x) = η⁻¹*o.proxDisplacement (t*η) x := by
  rw [ProxObjective.proxDisplacement_eq _ ht,ProxObjective.proxDisplacement_eq _ (mul_pos ht hη),
    rescale_prox o hη ht,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]

theorem rescale_envelope (o : ProxObjective H F) (hη : 0<η) (ht : 0<t) (x : Euc d) :
    envelopeAt (scaleObjective o hη) (η⁻¹ • x) t = η⁻¹*moreau o (t*η) (mul_pos ht hη) x := by
  simp only [envelopeAt,dite_eq_left ht,moreau,rescale_prox o hη ht,rescale_displacement o hη ht,
    scaleRisk,smul_smul,mul_inv_cancel₀ hη.ne',one_smul]
  field_simp [hη.ne',ht.ne']

variable {Ω : Type*}
theorem rescale_rowRadius (o : ProxObjective H F) (hη : 0<η) (W : ℕ → Ω → H)
    (n : ℕ) {j : ℕ} (hj : 0<j) (w : Ω) :
    rowRadius (scaleObjective o hη) (scaledPath η W) n j w =
      η⁻¹*panelMotion o η W (n-j) j w := by
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hD : lagDiameter (scaledPath η W) n j w=η⁻¹*windowMotion W (n-j) j w := by
    let A (i : ℕ) := ‖(W (n-j+i) w:Euc d)-W (n-j) w‖
    have e i : ‖scaledPath η W (n-j+i) w-scaledPath η W (n-j) w‖=η⁻¹*A i := by
      rw [scaledPath,scaledPath,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hη.le)]
    unfold lagDiameter windowMotion
    simp_rw [e]
    apply le_antisymm
    · apply Finset.sup'_le
      exact fun i hi ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' A hi) (inv_nonneg.mpr hη.le)
    · obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := j)) A
      rw [he]
      exact Finset.le_sup' (fun i ↦ η⁻¹*A i) ha
  unfold rowRadius panelMotion
  rw [hD,scaledPath,rescale_displacement o hη hj',mul_add]

end LastIterate.Refined
