module
public import LastIterate.Refinement.ChargeRecords
public import LastIterate.Refinement.RunDiscard
/-! Sum the conditional discard charges over exactly the adjacent pairs
of the actual interval protocol, from the initial stopping history. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {G : Filtration ℕ mΩ}
namespace IntervalRecords
theorem stopped_payload (J : IntervalRecords G n) (A : Payload) (ha : InInterval A)
    (F : ℕ → Ω → ℝ) (C : ℝ) (hC : 0≤C) (cap : ℕ) (hcap : ∀ w,((J.derived A ha).live w).card≤cap)
    (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,J.pick s w=some (l,k) → τ w≤s)
    (hi : ∀ N∈Finset.Icc 1 n,Integrable (F N) P)
    (hloc : ∀ s l k N,0<l → l≤k → s+k≤n → N∈A l k →
      ∀ᵐ w ∂P,J.pick s w=some (l,k) → P[F N | G s] w≤C) :
    P[fun w ↦ ∑ N∈(J.derived A ha).live w,F N w | hτ.measurableSpace] ≤ᵐ[P] fun _ ↦ C*(cap:ℝ) := by
  apply (J.derived A ha).stopped_opening_charge F C hC cap hcap τ hτ _ hi
  · intro N _ s
    have h s l k N : ∀ᵐ w ∂P,J.pick s w=some (l,k) → N∈A l k → P[F N | G s] w≤C := by
      by_cases hval : 0<l ∧ l≤k ∧ s+k≤n ∧ N∈A l k
      · filter_upwards [hloc s l k N hval.1 hval.2.1 hval.2.2.1 hval.2.2.2] with w hw
        exact fun h _ ↦ hw h
      · exact .of_forall fun w hp hN ↦ (hval ⟨(J.valid _ _ _ _ hp).1,(J.valid _ _ _ _ hp).2.1,(J.valid _ _ _ _ hp).2.2,hN⟩).elim
    filter_upwards [ae_all_iff.mpr (fun l ↦ ae_all_iff.mpr (fun k ↦ h s l k N))] with w hw
    intro hh; obtain ⟨l,k,hp,hN⟩ := (J.mem_slice A s N w).mp hh
    exact hw _ _ hp hN
  · intro s w N hN
    obtain ⟨l,k,hp,_⟩ := (J.mem_slice A s N w).mp hN
    exact hstart _ _ _ _ hp
end IntervalRecords

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {d : ℕ} {H K : Set (Euc d)} {f : Euc d → ℝ}
    {loss : Euc d → Z → ℝ} {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
theorem stopped_discard (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (o : ProxObjective K f) (hLip : ∀ x∈K,∀ y∈K,|f x-f y|≤‖x-y‖)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ) (hx : ∀ w,scaledPath η W n w∈K)
    (J : IntervalRecords (recordFiltration run.filtration rec hrec) n)
    (τ : Ω → ℕ) (hτ : IsStoppingTime (recordFiltration run.filtration rec hrec) (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,J.pick s w=some (l,k) → τ w≤s) {R : ℕ} (hR : 2≤R)
    (cap : ℕ) (hcap : ∀ w,((J.grids R hR).live w).card≤cap) (L : ℝ) (hL : 0≤L) :
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    (∀ j,0<j → j≤n → Integrable (fun w ↦ (rowRadius o X n j w)^4/(j:ℝ)^2) P) →
    (∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,J.pick s w=some (l,k) → P[fun v ↦ (rowRadius o X n j v)^4/(j:ℝ)^2 | G s] w≤L) →
    P[fun w ↦ ∑ N∈J.children R w,badLoss o G P X n R N w | hτ.measurableSpace]
      ≤ᵐ[P] fun _ ↦ (discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2)*(cap:ℝ) := by
  intro G X hi hr
  let A := IntervalRecords.childPayload R
  let ha := IntervalRecords.child_in_interval hR
  have hrr : (2:ℝ)≤R := by exact_mod_cast hR
  have hlog : 0<log (2*(R:ℝ)) := log_pos (by linarith)
  have hC : 0≤discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2 := by dsimp [discardFactor]; positivity
  simp_rw [← J.child_live hR]
  apply J.stopped_payload A ha _ _ hC cap (fun w ↦ by rw [J.child_live hR]; exact (Finset.card_le_card (J.child_sub hR w)).trans (hcap w)) τ hτ hstart
  · intro N hh
    have hp : 0<N := (Finset.mem_Icc.mp hh).1
    have hX := (scaledPath_adapted run rec hrec (le_refl n)).mono (G.le n) le_rfl
    by_cases hM : N*R^2≤n
    · have hm := (run_row_measurable run hη rec hrec hM).1
      have hn := (run_row_measurable run hη rec hrec (Finset.mem_Icc.mp hh).2).2.2
      have hNM := Nat.le_mul_of_pos_right N (pow_pos (by omega : 0<R) 2)
      have h₁ : 0<(N:ℝ)/8 := by positivity
      have h₂ : (N:ℝ)/8≤((N*R^2:ℕ):ℝ)/8 := by gcongr
      simp only [badLoss,ite_eq_left hM]
      exact ((envelopeDiff_memLp o hLip hX hx h₁ h₂).integrable (by norm_num)).indicator (badPair_measurable hm hn R)
    · simp [badLoss,hM]
  · intro s l k N hl hlk hsk hN
    have hp : l≤N := by
      obtain ⟨i,hi,hq⟩ := Finset.mem_image.mp hN
      exact (integerGrid_bounds hl hlk hR (grid_mem_iff.mpr ⟨i,(mem_range.mp hi).le,hq⟩)).1
    have hd := IntervalRecords.child_donor_le hR hl hlk hN
    exact run_discard_local run hη o hLip rec hrec hx (s:=s) (hl.trans_le hp) hR (by omega) {w | J.pick s w=some (l,k)} L hL
      (fun j hj hjM ↦ hi j hj (by omega)) (fun j hj hjM ↦ hr s l k j hj (hjM.trans hd))
end LastIterate.Refinement
