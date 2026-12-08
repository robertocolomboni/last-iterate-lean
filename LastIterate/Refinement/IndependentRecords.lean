module
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Process.Filtration
/-! See PAPER-TO-LEAN.md for the current manuscript correspondence.

 -/
public section
namespace LastIterate.Refinement
open Set MeasureTheory ProbabilityTheory Filter MeasurableSpace
variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def rectangles (F U : MeasurableSpace Ω) : Set (Set Ω) :=
  {A | ∃ B,MeasurableSet[F] B ∧ ∃ C,MeasurableSet[U] C ∧ A=B∩C}
omit mΩ in
private theorem rectangles_pi (F U : MeasurableSpace Ω) : IsPiSystem (rectangles F U) := by
  rintro _ ⟨B,hB,C,hC,rfl⟩ _ ⟨D,hD,A,hA,rfl⟩ _
  exact ⟨B∩D,hB.inter hD,C∩A,hC.inter hA,by ext; simp [and_assoc,and_left_comm]⟩
omit mΩ in
private theorem rectangles_gen (F U : MeasurableSpace Ω) : F⊔U=generateFrom (rectangles F U) := by
  apply le_antisymm
  · apply sup_le
    · intro B hB; exact .basic _ ⟨B,hB,univ,MeasurableSet.univ,(inter_univ _).symm⟩
    · intro C hC; exact .basic _ ⟨univ,MeasurableSet.univ,C,hC,(univ_inter _).symm⟩
  · apply generateFrom_le; rintro _ ⟨B,hB,C,hC,rfl⟩
    exact ((le_sup_left : F≤F⊔U) _ hB).inter ((le_sup_right : U≤F⊔U) _ hC)

theorem independent_restriction {D U : MeasurableSpace Ω} (hD : D≤mΩ) (hU : U≤mΩ)
    (hind : Indep D U P) {X : Ω → E} (hm : StronglyMeasurable[D] X) (hi : Integrable X P)
    {B C : Set Ω} (hB : MeasurableSet[D] B) (hC : MeasurableSet[U] C) :
    (∫ w in B∩C,X w ∂P)=P.real C • ∫ w in B,X w ∂P := by
  let Z := B.indicator X
  have hZ : Integrable Z P := hi.indicator (hD _ hB)
  have he := condExp_indep_eq hD hU (hm.indicator hB) hind
  calc
    _ = ∫ w in C,Z w ∂P := by rw [show (∫ w in C,Z w ∂P)=_ from setIntegral_indicator (hD _ hB),inter_comm]
    _ = ∫ w in C,P[Z | U] w ∂P := (setIntegral_condExp hU hZ hC).symm
    _ = ∫ _ in C,(∫ w,Z w ∂P) ∂P := integral_congr_ae (ae_restrict_of_ae he)
    _ = _ := by rw [setIntegral_const,show (∫ w,Z w ∂P)=_ from integral_indicator (hD _ hB)]

theorem condExp_adjoin_independent {F U D : MeasurableSpace Ω} (hFD : F≤D) (hD : D≤mΩ) (hU : U≤mΩ)
    (hind : Indep D U P) {X : Ω → E} (hm : StronglyMeasurable[D] X) (hi : Integrable X P) :
    P[X | F⊔U] =ᵐ[P] P[X | F] := by
  let Y := P[X | F]
  let := mΩ
  have hF := hFD.trans hD
  have hsup : F⊔U≤mΩ := sup_le hF hU
  have hYm : StronglyMeasurable[F] Y := stronglyMeasurable_condExp
  have hYi : Integrable Y P := integrable_condExp
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq hsup hi (fun _ _ _ ↦ hYi.integrableOn) _ ((hYm.mono (le_sup_left : F≤F⊔U)).aestronglyMeasurable)
  intro s hs _
  induction s,hs using MeasurableSpace.induction_on_inter (rectangles_gen F U) (rectangles_pi F U) with
  | empty => simp
  | basic s hs =>
    obtain ⟨B,hB,C,hC,rfl⟩ := hs
    rw [independent_restriction hD hU hind (hYm.mono hFD) hYi (hFD _ hB) hC,
      independent_restriction hD hU hind hm hi (hFD _ hB) hC]
    rw [show (∫ w in B,Y w ∂P)=_ from setIntegral_condExp hF hi hB]
  | compl s hsm ih =>
    rw [setIntegral_compl (hsup _ hsm) hYi,setIntegral_compl (hsup _ hsm) hi,
      show (∫ w,Y w ∂P)=_ from integral_condExp hF,ih (measure_lt_top P s)]
  | iUnion s hdis hm ih =>
    rw [integral_iUnion (fun i ↦ hsup _ (hm i)) hdis hYi.integrableOn,
      integral_iUnion (fun i ↦ hsup _ (hm i)) hdis hi.integrableOn]
    exact tsum_congr fun i ↦ ih i (measure_lt_top P _)

/-- A progressively revealed subfield can depend jointly on the actual
learner history and independent auxiliary variables. It need not itself
be independent of the learner. -/
theorem condExp_records_between {F U D K : MeasurableSpace Ω} (hFD : F≤D) (hD : D≤mΩ) (hU : U≤mΩ)
    (hind : Indep D U P) (hl : F≤K) (hr : K≤F⊔U) {X : Ω → E}
    (hm : StronglyMeasurable[D] X) (hi : Integrable X P) :
    P[X | K] =ᵐ[P] P[X | F] := by
  let := mΩ
  have hsup : F⊔U≤mΩ := sup_le (hFD.trans hD) hU
  have h := (condExp_condExp_of_le (μ:=P) (f:=X) hr hsup).symm
  have he := condExp_congr_ae (m:=K) (condExp_adjoin_independent hFD hD hU hind hm hi)
  refine h.trans (he.trans ?_)
  rw [condExp_of_stronglyMeasurable (hr.trans hsup) (stronglyMeasurable_condExp.mono hl) integrable_condExp]

@[expose, instance_reducible] def revealedHistory (F : Filtration ℕ mΩ) (records : ℕ → MeasurableSpace Ω) (i : ℕ) :
    MeasurableSpace Ω := F i ⊔ ⨆ (s : ℕ) (_ : s ≤ i),records s

theorem revealedHistory_bounds (F : Filtration ℕ mΩ) (records : ℕ → MeasurableSpace Ω)
    (U : MeasurableSpace Ω) (hr : ∀ s,records s≤F s⊔U) (i : ℕ) :
    F i ≤ revealedHistory (mΩ:=mΩ) F records i ∧ revealedHistory (mΩ:=mΩ) F records i ≤ F i⊔U := by
  let := mΩ
  refine ⟨le_sup_left,sup_le le_sup_left (iSup_le fun s ↦ iSup_le fun hs ↦ (hr s).trans (sup_le_sup_right (F.mono hs) U))⟩

theorem revealed_update_expectation (F : Filtration ℕ mΩ) (records : ℕ → MeasurableSpace Ω)
    {U : MeasurableSpace Ω} (hU : U≤mΩ) (hr : ∀ s,records s≤F s⊔U) {n i : ℕ} (hin : i≤n)
    (hind : Indep (F n) U P) {X : Ω → E} (hm : StronglyMeasurable[F n] X) (hi : Integrable X P) :
    P[X | revealedHistory (mΩ:=mΩ) F records i] =ᵐ[P] P[X | F i] := by
  let := mΩ
  exact condExp_records_between (F.mono hin) (F.le n) hU hind (revealedHistory_bounds F records U hr i).1
    (revealedHistory_bounds F records U hr i).2 hm hi
end LastIterate.Refinement
