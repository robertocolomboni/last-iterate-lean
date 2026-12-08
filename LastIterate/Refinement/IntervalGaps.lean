module
public import LastIterate.Refinement.IntervalRecords
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.
 -/
public section
namespace LastIterate.Refinement
open Set Real Finset MeasureTheory Filter
open scoped BigOperators
variable {d : ℕ} {H : Set (Euc d)} {F : Euc d → ℝ}
@[expose] noncomputable def envelopeAt (o : ProxObjective H F) (x : Euc d) (t : ℝ) : ℝ :=
  if hp : 0<t then moreau o t hp x else 0
@[expose] noncomputable def gridLevel (o : ProxObjective H F) (x : Euc d) (l R i : ℕ) : ℝ :=
  envelopeAt o x ((physicalLag l R i:ℝ)/8)

theorem interval_telescope (o : ProxObjective H F) (x : Euc d) {l k R : ℕ}
    (hl : 0<l) (hlk : l≤k) (hR : 2≤R) :
    let t := lastExponent l k R
    envelopeAt o x l-envelopeAt o x k ≤ gridLevel o x l R t-envelopeAt o x k+
      ∑ i∈range t,(gridLevel o x l R i-gridLevel o x l R (i+1)) := by
  intro t
  have he (j : ℕ) : (∑ i∈range j,(gridLevel o x l R i-gridLevel o x l R (i+1)))=
      gridLevel o x l R 0-gridLevel o x l R j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,ih]; ring
  have hL : 0<(l:ℝ) := Nat.cast_pos.mpr hl
  have h0 := moreau_antitone o (by positivity : (0:ℝ)<l/8) (integerGrid_entry hl hlk hR).2.2.2 x
  have h : envelopeAt o x l≤gridLevel o x l R 0 := by
    simpa [envelopeAt,gridLevel,physicalLag,hL,show 0<(l:ℝ)/8 by positivity] using h0
  rw [he]; linarith only [h]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
theorem grid_interval_moments (o : ProxObjective H F) (hLip : ∀ x∈H,∀ y∈H,|F x-F y|≤‖x-y‖)
    (X : ℕ → Ω → Euc d) {n l k R : ℕ} (hl : 0<l) (hlk : l≤k) (hkn : k≤n) (hR : 2≤R)
    (hm : Measurable (X n)) (hx : ∀ w,X n w∈H) {m : MeasurableSpace Ω} (hmle : m≤mΩ) (E : Set Ω) (K : ℝ)
    (hRi : ∀ j,0<j → j≤k → Integrable (fun w ↦ (rowRadius o X n j w)^4/(j:ℝ)^2) P)
    (hR4 : ∀ j,0<j → j≤k → ∀ᵐ w ∂P,w∈E → P[fun v ↦ (rowRadius o X n j v)^4/(j:ℝ)^2 | m] w≤K) :
    let t := lastExponent l k R
    let h i w := gridLevel o (X n w) l R i
    let U w := h t w-envelopeAt o (X n w) k
    let V i w := h i w-h (i+1) w
    let L := 64*Real.log (2*(R:ℝ))^2*max 1 K
    (Integrable (fun w ↦ U w^2) P ∧ ∀ᵐ w ∂P,w∈E → P[fun v ↦ U v^2 | m] w≤L) ∧
      ∀ i<t, Integrable (fun w ↦ V i w^2) P ∧ ∀ᵐ w ∂P,w∈E → P[fun v ↦ V i v^2 | m] w≤L := by
  intro t h U V L
  let := mΩ
  have hr : (2:ℝ)≤R := by exact_mod_cast hR
  have hpp i : 0<((physicalLag l R i:ℝ)/8) := by
    have hp : 0<(physicalLag l R i:ℝ) := Nat.cast_pos.mpr (physicalLag_pos hl (by omega : 0<R) i); positivity
  have hk : 0<(k:ℝ) := Nat.cast_pos.mpr (hl.trans_le hlk)
  obtain ⟨_,hMk,hgap,_⟩ := integerGrid_entry hl hlk hR
  constructor
  · have h₁ := log_grid_gap_moment o hLip X hkn hm hx hmle E K hRi hR4 hr (hpp t) hMk le_rfl hgap
    simpa only [U,h,L,gridLevel,envelopeAt,dite_eq_left (hpp t),dite_eq_left hk] using h₁
  · intro i hi
    have hnext := (physicalLag_strict hl hR).monotone (show i+1≤t by omega)
    have htop := (grid_extent hl hlk hR).1
    have hsub : (physicalLag l R (i+1):ℝ)/8≤k := by
      have hh : (physicalLag l R (i+1):ℝ)≤k := Nat.cast_le.mpr (hnext.trans htop)
      linarith only [hh,hk]
    have hmon : (physicalLag l R i:ℝ)/8≤(physicalLag l R (i+1):ℝ)/8 := by
      gcongr; exact_mod_cast (physicalLag_strict hl hR).monotone (Nat.le_succ i)
    have hrat : (physicalLag l R (i+1):ℝ)/8 ≤ 8*(R:ℝ)^2*((physicalLag l R i:ℝ)/8) := by
      rw [physicalLag_succ]; push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg (physicalLag l R i) (α:=ℝ)) (sq_nonneg (R:ℝ))]
    have h₁ := log_grid_gap_moment o hLip X hkn hm hx hmle E K hRi hR4 hr (hpp i) hmon hsub hrat
    simpa only [V,h,L,gridLevel,envelopeAt,dite_eq_left (hpp i),dite_eq_left (hpp (i+1))] using h₁
end LastIterate.Refinement
