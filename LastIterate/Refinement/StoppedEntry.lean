module
public import LastIterate.Refinement.StoppedDiscard
public import LastIterate.Refinement.MatrixMean
/-! Charge at most one initial gap per opened interval (not per lag).
The first physical grid point can vary with the lower endpoint l, but
k/(8R²) is always a lower envelope parameter than that first point/8. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory Filter
open scoped BigOperators Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d n : ℕ} {G : Filtration ℕ mΩ} {H : Set (Euc d)} {f : Euc d → ℝ}

@[expose] noncomputable def entrance (o : ProxObjective H f) (X : ℕ → Ω → Euc d) (n R k : ℕ) (w : Ω) : ℝ :=
  envelopeAt o (X n w) ((k:ℝ)/(8*(R:ℝ)^2))-envelopeAt o (X n w) k
omit mΩ in
theorem entry_dominates (o : ProxObjective H f) (X : ℕ → Ω → Euc d) (w : Ω) {R l k : ℕ}
    (hl : 0<l) (hlk : l≤k) (hR : 2≤R) :
    gridLevel o (X n w) l R (lastExponent l k R)-envelopeAt o (X n w) k≤entrance o X n R k w := by
  have h₁ : 0<(k:ℝ) := Nat.cast_pos.mpr (hl.trans_le hlk)
  have h₂ : 0<(R:ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 0<(k:ℝ)/(8*(R:ℝ)^2) := by positivity
  have hle := (div_le_iff₀ (by positivity : 0<8*(R:ℝ)^2)).mpr
    ((integerGrid_entry hl hlk hR).2.2.1.trans_eq (mul_comm ..))
  have h := moreau_antitone o hu hle (X n w)
  exact sub_le_sub_right (by simpa only [gridLevel,envelopeAt,dite_eq_left hu,dite_eq_left (hu.trans_le hle)] using h) _

theorem stopped_entry (o : ProxObjective H f) (hLip : ∀ x∈H,∀ y∈H,|f x-f y|≤‖x-y‖)
    (X : ℕ → Ω → Euc d) (hm : Measurable (X n)) (hx : ∀ w,X n w∈H)
    (J : IntervalRecords G n) (τ : Ω → ℕ) (hτ : IsStoppingTime G (fun w ↦ (τ w:WithTop ℕ)))
    (hstart : ∀ s w l k,J.pick s w=some (l,k) → τ w≤s) {R : ℕ} (hR : 2≤R)
    (B : ℕ) (hB : ∀ w,(J.dates w).card≤B) (L : ℝ)
    (hRi : ∀ j,0<j → j≤n → Integrable (fun w ↦ (rowRadius o X n j w)^4/(j:ℝ)^2) P)
    (hrad : ∀ s l k j,0<j → j≤k → ∀ᵐ w ∂P,J.pick s w=some (l,k) → P[fun v ↦ (rowRadius o X n j v)^4/(j:ℝ)^2 | G s] w≤L) :
    P[fun w ↦ ∑ k∈(J.derived IntervalRecords.topPayload IntervalRecords.top_in_interval).live w,entrance o X n R k w | hτ.measurableSpace]
      ≤ᵐ[P] fun _ ↦ (8*log (2*(R:ℝ))*sqrt (max 1 L))*(B:ℝ) := by
  have hrr : (2:ℝ)≤R := by exact_mod_cast hR
  have hr : 0<(R:ℝ) := by linarith
  let T := 8*(R:ℝ)^2
  have hT : 0<T := by dsimp [T]; positivity
  have hT' : 1≤T := by dsimp [T]; nlinarith [sq_nonneg ((R:ℝ)-2)]
  have hlog : 0<log (2*(R:ℝ)) := log_pos (by linarith)
  have hbound (k : ℕ) (hk : 0<k) : 0<(k:ℝ)/T ∧ (k:ℝ)/T≤k :=
    ⟨div_pos (Nat.cast_pos.mpr hk) hT,div_le_self (Nat.cast_nonneg _) hT'⟩
  apply J.stopped_payload _ _ _ _ (by positivity) B (fun w ↦ (J.top_count w).trans (hB w)) τ hτ hstart
  · intro k hh
    have h := hbound k (Finset.mem_Icc.mp hh).1
    exact (envelopeDiff_memLp o hLip hm hx h.1 h.2).integrable (by norm_num)
  · intro s l k N hl hlk hsk hh
    obtain rfl : N=k := Finset.mem_singleton.mp hh
    have hk := hl.trans_le hlk
    have hn : N≤n := by omega
    obtain ⟨ha,hab⟩ := hbound N hk
    let E := {w | J.pick s w=some (l,N)}
    let F := entrance o X n R N
    have he : (N:ℝ)≤T*((N:ℝ)/T) := by rw [mul_comm,div_mul_cancel₀ _ hT.ne']
    obtain ⟨hi,hc⟩ := log_grid_gap_moment o hLip X hn hm hx (G.le s) E L
      (fun j hj hjN ↦ hRi j hj (hjN.trans hn)) (fun j hj hjN ↦ hrad s l N j hj hjN)
      hrr ha hab le_rfl he
    have hif : Integrable (fun w ↦ ‖F w‖^(2:ℝ)) P := by
      simpa only [F,entrance,envelopeAt,← show T=8*(R:ℝ)^2 from rfl,dite_eq_left ha,dite_eq_left (Nat.cast_pos.mpr hk),
        Real.rpow_two,Real.norm_eq_abs,sq_abs] using hi
    have hj := Integrable.norm_condExp_rpow_le (m:=G s) (by norm_num : (1:ℝ)≤2) hif
    have hJ : (fun w ↦ (P[F | G s] w)^2)≤ᵐ[P] P[fun w ↦ (F w)^2 | G s] := by
      simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hj
    have hF : F=fun w ↦ moreau o ((N:ℝ)/T) ha (X n w)-moreau o N (Nat.cast_pos.mpr hk) (X n w) := by
      ext w; simp only [F,entrance,envelopeAt,← show T=8*(R:ℝ)^2 from rfl,dite_eq_left ha,dite_eq_left (Nat.cast_pos.mpr hk)]
    have hmax : 0≤max 1 L := zero_le_one.trans (le_max_left ..)
    filter_upwards [hJ,hc] with w hj hc
    intro hp
    apply (le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity))
    change (P[F | G s] w)^2≤_
    apply hj.trans
    rw [hF]
    exact (hc hp).trans_eq (by rw [mul_pow,sq_sqrt hmax]; ring)
end LastIterate.Refinement
