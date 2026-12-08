module
public import LastIterate.Refinement.LagOrder
/-! The receiver lags of consecutive pairs in each *actually opened*
grid; their donor is R² times the receiver, and their ranks really are
consecutive even in the union of all earlier and later grids. -/
public section
namespace LastIterate.Refinement
open Finset Real MeasureTheory
open scoped BigOperators RealInnerProductSpace Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ} {G : Filtration ℕ mΩ}
namespace IntervalRecords
@[expose] def edgesAt (J : IntervalRecords G n) (R s : ℕ) (w : Ω) : Finset ℕ :=
  match J.pick s w with
  | none => ∅
  | some (l,k) => (range (lastExponent l k R)).image (physicalLag l R)
@[expose] noncomputable def children (J : IntervalRecords G n) (R : ℕ) (w : Ω) : Finset ℕ :=
  (J.dates w).biUnion (fun s ↦ J.edgesAt R s w)
theorem mem_children (J : IntervalRecords G n) (R N : ℕ) (w : Ω) :
    N∈J.children R w ↔ ∃ s l k i,J.pick s w=some (l,k) ∧ i<lastExponent l k R ∧ physicalLag l R i=N := by
  constructor
  · intro h; obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp h
    cases e : J.pick s w with
    | none => simp [edgesAt,e] at hs
    | some p =>
      obtain ⟨l,k⟩ := p; simp only [edgesAt,e,mem_image,mem_range] at hs
      obtain ⟨i,hi,rfl⟩ := hs; exact ⟨s,l,k,i,e,hi,rfl⟩
  · rintro ⟨s,l,k,i,hp,hi,rfl⟩
    exact Finset.mem_biUnion.mpr ⟨s,J.in_dates hp,by simpa only [edgesAt,hp,mem_image,mem_range] using
      (show ∃ j,j<lastExponent l k R ∧ physicalLag l R j=physicalLag l R i from ⟨i,hi,rfl⟩)⟩

theorem live_at (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) {s l k N : ℕ} {w : Ω}
    (hp : J.pick s w=some (l,k)) (hh : N∈integerGrid l k R) : N∈(J.grids R hR).live w := by
  rw [J.live_union hR]
  exact Finset.mem_biUnion.mpr ⟨s,J.in_dates hp,(J.mem_atDate R s N w).mpr ⟨l,k,hp,hh⟩⟩

theorem exact_neighbors (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (w : Ω)
    (hc : ∀ s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l)
    {N : ℕ} (hN : N∈J.children R w) :
    let S := (J.grids R hR).live w
    let M := N*R^2
    N∈S ∧ M∈S ∧ lagIndex S N=lagIndex S M+1 := by
  obtain ⟨s,l,k,i,hp,hi,rfl⟩ := (J.mem_children R N w).mp hN
  intro S M
  obtain ⟨hl,hlk,_⟩ := J.valid _ _ _ _ hp
  let N := physicalLag l R i
  have hM : M=physicalLag l R (i+1) := (physicalLag_succ l R i).symm
  have hh₁ : N∈integerGrid l k R := grid_mem_iff.mpr ⟨i,hi.le,rfl⟩
  have hh₂ : M∈integerGrid l k R := grid_mem_iff.mpr ⟨i+1,hi,hM.symm⟩
  have h₁ := J.live_at hR hp hh₁
  have h₂ := J.live_at hR hp hh₂
  have hNM : N<M := by rw [hM]; exact physicalLag_strict hl hR (Nat.lt_succ_self i)
  refine ⟨h₁,h₂,lagIndex_next S h₂ h₁ hNM ?_⟩
  intro T hT hNT hTM
  rw [show S=(J.dates w).biUnion (fun s ↦ J.atDate R s w) from J.live_union hR w] at hT
  obtain ⟨t,_,hh⟩ := Finset.mem_biUnion.mp hT
  obtain ⟨l',k',hp',hg'⟩ := (J.mem_atDate R t T w).mp hh
  obtain ⟨hl',hlk',_⟩ := J.valid _ _ _ _ hp'
  obtain ⟨lT,Tk⟩ := integerGrid_bounds hl' hlk' hR hg'
  have hNl := (integerGrid_bounds hl hlk hR hh₁).1
  have hMk := (integerGrid_bounds hl hlk hR hh₂).2
  rcases lt_trichotomy s t with hst|rfl|hts
  · have := hc _ _ hst _ _ _ _ hp hp'; omega
  · rw [hp] at hp'; simp only [Option.some.injEq,Prod.mk.injEq] at hp'
    obtain ⟨rfl,rfl⟩ := hp'
    obtain ⟨j,_,rfl⟩ := grid_mem_iff.mp hg'
    have h₃ : i<j := (physicalLag_strict hl hR).lt_iff_lt.mp hNT
    rw [hM] at hTM; have h₄ := (physicalLag_strict hl hR).lt_iff_lt.mp hTM; omega
  · have := hc _ _ hts _ _ _ _ hp' hp; omega

theorem children_mass {d : ℕ} (J : IntervalRecords G n) {R : ℕ} (hR : 2≤R) (hd : 0<d)
    (w : Ω) (hc : ∀ s t,s<t → ∀ l k l' k',J.pick s w=some (l,k) → J.pick t w=some (l',k') → 2*k'≤l)
    (v y : ℕ → Euc d) :
    let S := (J.grids R hR).live w
    (∑ N∈J.children R w,|⟪truncate R (v (N*R^2)),truncate R (y N)⟫|) ≤
      sqrt (2*d*log (1+(S.card:ℝ)/d))*sqrt ((R:ℝ)^2*((∑ N∈S,‖y N‖^2)+rowPairs S (fun M N ↦ |⟪v M,y N⟫|))) := by
  intro S
  let D := J.children R w
  let I N := lagIndex S (N*R^2)
  let v' i := v (lagAt S i)
  let y' i := y (lagAt S i)
  have hRpos : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hf N (hh : N∈D) := J.exact_neighbors hR w hc hh
  have hi : Set.InjOn I D := by
    intro a ha b hb he
    have hz := congrArg (lagAt S) he
    change lagAt S (lagIndex S (a*R^2))=lagAt S (lagIndex S (b*R^2)) at hz
    rw [lagAt_index S (hf a ha).2.1,lagAt_index S (hf b hb).2.1] at hz
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0<R^2) hz
  have hlim i (hi : i∈D.image I) : i+1<S.card := by
    obtain ⟨N,hN,rfl⟩ := mem_image.mp hi
    rw [show I N+1=lagIndex S N from (hf N hN).2.2.symm]; exact lagIndex_lt S (hf N hN).1
  have hmatrix := consecutive_pairs hRpos hd v' y' S.card (D.image I) hlim
  rw [sum_image hi] at hmatrix
  have he N (hN : N∈D) : |⟪truncate R (v' (I N)),truncate R (y' (I N+1))⟫|=
      |⟪truncate R (v (N*R^2)),truncate R (y N)⟫| := by
    have hei : I N+1=lagIndex S N := (hf N hN).2.2.symm
    change |⟪truncate R (v (lagAt S (I N))),truncate R (y (lagAt S (I N+1)))⟫|=_
    rw [hei,lagAt_index S (hf N hN).1,show lagAt S (I N)=N*R^2 from lagAt_index S (hf N hN).2.1]
  rw [sum_congr rfl he,show crossMass v' y' S.card=_ from chronological_mass S v y] at hmatrix
  exact hmatrix
end IntervalRecords
end LastIterate.Refinement
