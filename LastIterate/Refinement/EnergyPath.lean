module
public import LastIterate.Refinement.StoppedEntry
/-! Exact original endpoints and pathwise telescope on the entire
realized family of opened (including later rejected) intervals. -/
public section
namespace LastIterate.Refinement
open Real Set Finset MeasureTheory
open scoped BigOperators Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n d : ℕ} {G : Filtration ℕ mΩ}
    {H : Set (Euc d)} {f : Euc d → ℝ}

@[expose] noncomputable def increment (o : ProxObjective H f) (X : ℕ → Ω → Euc d) (n R N : ℕ) (w : Ω) : ℝ :=
  envelopeAt o (X n w) ((N:ℝ)/8)-envelopeAt o (X n w) ((N*R^2:ℕ)/8:ℝ)
namespace IntervalRecords
@[expose] noncomputable def energyAt (J : IntervalRecords G n) (h : ℕ → Ω → ℝ) (s : ℕ) (w : Ω) : ℝ :=
  match J.pick s w with | none => 0 | some (l,k) => h l w-h k w
@[expose] noncomputable def energy (J : IntervalRecords G n) (h : ℕ → Ω → ℝ) (w : Ω) : ℝ :=
  ∑ s∈J.dates w,J.energyAt h s w

theorem energy_telescope (J : IntervalRecords G n) (o : ProxObjective H f) (X : ℕ → Ω → Euc d)
    {R : ℕ} (hR : 2≤R) (w : Ω)
    (hc : ∀ s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l) :
    J.energy (fun j v ↦ envelopeAt o (X n v) j) w ≤
      (∑ k∈(J.derived topPayload top_in_interval).live w,entrance o X n R k w)+
      ∑ N∈J.children R w,increment o X n R N w := by
  rw [←J.child_live hR,J.sum_derived _ _ w hc,J.sum_derived _ _ w hc,←sum_add_distrib]
  apply sum_le_sum; intro s _
  cases he : J.pick s w with
  | none => simp [energyAt,slice,he]
  | some p =>
    obtain ⟨l,k⟩ := p
    obtain ⟨hl,hlk,_⟩ := J.valid _ _ _ _ he
    have hh := interval_telescope o (X n w) hl hlk hR
    have hb := entry_dominates (n:=n) o X w hl hlk hR
    simp only [energyAt,slice,he,topPayload,sum_singleton,childPayload]
    rw [sum_image (physicalLag_strict hl hR).injective.injOn]
    refine hh.trans (add_le_add hb ?_)
    apply sum_le_sum; intro i _
    simp only [gridLevel,increment,physicalLag_succ]
    exact le_rfl

theorem sum_row_errors (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (w : Ω)
    (hc : ∀ s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l)
    (C E : ℕ → ℝ)
    (hC : ∀ N∈(J.grids R hR).live w,0≤C N) (hE : ∀ N∈(J.grids R hR).live w,0≤E N) :
    (∑ N∈J.children R w,(C (N*R^2)+E N)) ≤ ∑ N∈(J.grids R hR).live w,(C N+E N) := by
  rw [sum_add_distrib,sum_add_distrib]; apply add_le_add
  · let a (N : ℕ) := N*R^2
    have hinj : Function.Injective a := fun _ _ he ↦ Nat.eq_of_mul_eq_mul_right (by positivity : 0<R^2) he
    have hs : (J.children R w).image a⊆(J.grids R hR).live w := by
      intro M hM; obtain ⟨N,hN,rfl⟩ := mem_image.mp hM
      exact (J.exact_neighbors hR w hc hN).2.1
    change (∑ N∈J.children R w,C (a N))≤_
    rw [← sum_image hinj.injOn]
    exact sum_le_sum_of_subset_of_nonneg hs (fun N hN _ ↦ hC N hN)
  · exact sum_le_sum_of_subset_of_nonneg (J.child_sub hR w) (fun N hN _ ↦ hE N hN)
end IntervalRecords
end LastIterate.Refinement
