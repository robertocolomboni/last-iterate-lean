module
public import LastIterate.Panel.Selection
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Compact weight parameters for moving finite hulls.  Coordinates and
points both vary; repeated entries in a list cause no injectivity premise. -/
@[expose] public section
namespace LastIterate.Panel.Commit
open Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

def weights (k : ℕ) : Set (Fin k → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}
abbrev Wt (k : ℕ) := ↥(weights k)

theorem closed_weights (k : ℕ) : IsClosed (weights k) := by
  have he : weights k = (⋂ i : Fin k, {p : Fin k → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
    ext p; simp [weights]
  rw [he]; exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

instance : CompactSpace (Wt k) := isCompact_iff_compactSpace.mp <| isCompact_Icc.of_isClosed_subset
  (s := Icc (0 : Fin k → ℝ) 1) (closed_weights k) (by
    intro p hp; refine ⟨hp.1,fun i ↦ ?_⟩
    calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
         _ = 1 := hp.2)

def vertex (i : Fin k) : Wt k :=
  ⟨fun j ↦ if j=i then 1 else 0, by
    constructor
    · intro j; by_cases h : j=i <;> simp [h]
    · simp⟩

noncomputable def bary (v : Fin k → E) (p : Wt k) : E := ∑ i, p.val i • v i

theorem bary_mem (v : Fin k → E) (p : Wt k) : bary v p ∈ convexHull ℝ (range v) :=
  mem_convexHull_of_exists_fintype p.val v p.2.1 p.2.2 (fun i ↦ mem_range_self i) rfl

theorem bary_range (v : Fin k → E) : range (bary v) = convexHull ℝ (range v) := by
  classical
  refine subset_antisymm (by rintro _ ⟨p,rfl⟩; exact bary_mem v p) ?_
  rw [convexHull_range_eq_exists_affineCombination]
  rintro y ⟨s,w,hp,hs,hy⟩
  let t (i : Fin k) := if i∈s then w i else 0
  have hsum : ∑ i, t i = 1 := by simpa [t,Finset.sum_ite_mem] using hs
  refine ⟨⟨t,fun i ↦ by simp only [t]; split_ifs with h; exacts [hp i h,le_rfl],hsum⟩,?_⟩
  rw [← hy, Finset.affineCombination_eq_linear_combination _ _ _ hs]
  simp [bary,t,ite_smul,Finset.sum_ite_mem]

theorem continuous_bary : Continuous (fun a : (Fin k → E) × Wt k ↦ bary a.1 a.2) := by
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
    ((continuous_apply i).comp continuous_fst)

/-- Compact weights make membership in a varying hull a closed condition
on both the center and the list. -/
theorem closed_hull_incidence : IsClosed {p : E × (Fin k → E) | p.1 ∈ convexHull ℝ (range p.2)} := by
  let C := {t : (E × (Fin k → E)) × Wt k | t.1.1 = bary t.1.2 t.2}
  have hc : IsClosed C := isClosed_eq (continuous_fst.comp continuous_fst)
    (continuous_bary.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have he : Prod.fst '' C = {p : E × (Fin k → E) | p.1 ∈ convexHull ℝ (range p.2)} := by
    ext p
    change p ∈ Prod.fst '' C ↔ p.1 ∈ convexHull ℝ (range p.2)
    rw [← bary_range]; constructor
    · rintro ⟨⟨_,t⟩,h,rfl⟩; exact ⟨t,Eq.symm h⟩
    · rintro ⟨t,h⟩; exact ⟨(p,t),h.symm,rfl⟩
  exact he ▸ isClosedMap_fst_of_compactSpace C hc

/-- Parametrized continuous minimization: measurable at the initial
sigma-field after composition with any measurable forecast and lists. -/
theorem measurable_argmin {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [CompactSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y] (f : X × Y → ℝ) (hf : Continuous f) :
    ∃ g : X → Y, Measurable g ∧ ∀ x y, f (x,g x) ≤ f (x,y) := by
  let M (x : X) := {y : Y | ∀ w, f (x,y) ≤ f (x,w)}
  have hg : IsClosed {p : X × Y | p.2 ∈ M p.1} := by
    have he : {p : X × Y | p.2 ∈ M p.1} = ⋂ w : Y, {p | f p ≤ f (p.1,w)} := by ext p; simp [M]
    rw [he]; exact isClosed_iInter fun w ↦ isClosed_le hf (hf.comp (by fun_prop))
  apply selector_of_closed_hits M (fun x ↦ ?_) (fun x ↦ hg.preimage (continuous_const.prodMk continuous_id))
    (closed_hits_of_compact_graph M hg)
  obtain ⟨y,_,h⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α:=Y))
    (hf.comp (continuous_const.prodMk continuous_id) : Continuous (fun y ↦ f (x,y))).continuousOn
  exact ⟨y,fun w ↦ h (mem_univ w)⟩

end LastIterate.Panel.Commit
