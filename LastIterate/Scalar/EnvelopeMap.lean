module
public import LastIterate.MeasurableProx
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Maps.Proper.Basic

/-! The scalar upper comparison map: maximize over ALL allowed moves of
the observed sample, not a selected gradient oracle or proximal path. -/
@[expose] public section
namespace LastIterate.Scalar
open Set MeasureTheory
variable {a b : ℝ}
abbrev Ivl (a b : ℝ) := ↥(Icc a b)
abbrev Data (a b : ℝ) := C(Ivl a b,ℝ) × ℝ × Ivl a b

def Allowed (η h : ℝ) (f : C(Ivl a b,ℝ)) (y v : Ivl a b) : Prop :=
  ∀ u : Ivl a b, 2*η*(f y-f u) ≤ ((y:ℝ)-u)^2 - ((v:ℝ)-u)^2 + h^2

def pairs (η : ℝ) (d : Data a b) : Set (Ivl a b × Ivl a b) :=
  {t | t.1≤d.2.2 ∧ Allowed η d.2.1 d.1 t.1 t.2}

theorem graph_closed (η : ℝ) : IsClosed {p : Data a b × (Ivl a b × Ivl a b) | p.2 ∈ pairs η p.1} := by
  let D := Data a b × (Ivl a b × Ivl a b)
  let f (p : D) := p.1.1
  let y (p : D) := p.2.1
  let v (p : D) := p.2.2
  let x (p : D) := p.1.2.2
  let h (p : D) := p.1.2.1
  let A (u : Ivl a b) := {p : D | 2*η*(f p (y p)-f p u) ≤
    ((y p:ℝ)-u)^2 - ((v p:ℝ)-u)^2 + (h p)^2}
  have he : {p : D | p.2 ∈ pairs η p.1} = {p | y p ≤ x p} ∩ ⋂ u, A u := by
    ext p; simp [pairs,Allowed,A,f,y,v,h,x]
  rw [he]
  apply (isClosed_le (by unfold y; fun_prop) (by unfold x; fun_prop)).inter
  apply isClosed_iInter; intro u
  apply isClosed_le <;> dsimp [f,y,v,h] <;> fun_prop

def candidates (p : Ivl a b) (η : ℝ) (d : Data a b) : Set ℝ :=
  insert (p:ℝ) ((fun t : Ivl a b × Ivl a b ↦ (t.2:ℝ)) '' pairs η d)

theorem candidates_compact (p : Ivl a b) (η : ℝ) (d : Data a b) : IsCompact (candidates p η d) := by
  have hg : IsClosed (pairs η d) := (graph_closed η).preimage (continuous_const.prodMk continuous_id)
  exact (hg.isCompact.image (continuous_subtype_val.comp continuous_snd)).insert _

noncomputable def upper (p : Ivl a b) (η : ℝ) (d : Data a b) := sSup (candidates p η d)

theorem upper_greatest (p : Ivl a b) (η : ℝ) (d : Data a b) : IsGreatest (candidates p η d) (upper p η d) :=
  (candidates_compact p η d).isGreatest_sSup ⟨_,mem_insert ..⟩

theorem upper_spec (p : Ivl a b) (η : ℝ) (d : Data a b) :
    (p:ℝ)≤upper p η d ∧ upper p η d≤b ∧
    (upper p η d=(p:ℝ) ∨ ∃ y v : Ivl a b, y≤d.2.2 ∧ Allowed η d.2.1 d.1 y v ∧ (v:ℝ)=upper p η d) := by
  have ht := upper_greatest p η d
  refine ⟨ht.2 (mem_insert ..),?_,?_⟩
  · rcases ht.1 with he | ⟨⟨_,v⟩,_,he⟩
    · exact he ▸ p.2.2
    · exact he ▸ v.2.2
  · rcases ht.1 with he | ⟨⟨y,v⟩,⟨hy,hv⟩,he⟩
    · exact Or.inl he
    · exact Or.inr ⟨y,v,hy,hv,he⟩

theorem upper_monotone (p : Ivl a b) (η h : ℝ) (f : C(Ivl a b,ℝ)) :
    Monotone (fun x ↦ upper p η (f,h,x)) := by
  intro x w hxw
  refine (upper_greatest p η (f,h,w)).2 ?_
  rcases (upper_greatest p η (f,h,x)).1 with he | ⟨⟨y,v⟩,⟨hy,hv⟩,he⟩
  · exact Or.inl he
  · exact Or.inr ⟨(y,v),⟨hy.trans hxw,hv⟩,he⟩

theorem upper_semicontinuous (p : Ivl a b) (η : ℝ) :
    UpperSemicontinuous (upper p η) := by
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro r
  by_cases h : r ≤ (p:ℝ)
  · have he : upper p η ⁻¹' Ici r = univ := eq_univ_of_forall (fun d ↦ h.trans (upper_spec p η d).1)
    rw [he]; exact isClosed_univ
  · let C := {z : Data a b × (Ivl a b × Ivl a b) | z.2∈pairs η z.1 ∧ r ≤ (z.2.2:ℝ)}
    have hc : IsClosed C := (graph_closed η).inter (isClosed_le continuous_const
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    have he : Prod.fst '' C = upper p η ⁻¹' Ici r := by
      ext d; constructor
      · rintro ⟨⟨_,t⟩,⟨ht,hr⟩,rfl⟩
        exact hr.trans ((upper_greatest p η _).2 (.inr ⟨t,ht,rfl⟩))
      · intro hr
        rcases (upper_spec p η d).2.2 with he | ⟨y,v,hy,hv,he⟩
        · exact (h (he ▸ hr)).elim
        · exact ⟨(d,y,v),⟨⟨hy,hv⟩,he.symm ▸ hr⟩,rfl⟩
    exact he ▸ isClosedMap_fst_of_compactSpace C hc

theorem upper_joint {Z : Type*} [MeasurableSpace Z] (p : Ivl a b) (η : ℝ)
    (f : Z → C(Ivl a b,ℝ)) (h : Z → ℝ) (hf : ∀ v, Measurable (fun z ↦ f z v)) (hh : Measurable h) :
    Measurable (fun t : Ivl a b × Z ↦ upper p η (f t.2,h t.2,t.1)) :=
  (upper_semicontinuous p η).measurable.comp
    (((ContinuousMap.measurable_iff_eval.mpr hf).comp measurable_snd).prodMk ((hh.comp measurable_snd).prodMk measurable_fst))

end LastIterate.Scalar
