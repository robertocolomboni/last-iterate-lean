module

public import LastIterate.Panel.LocalSelection
public import LastIterate.Panel.LocalConditionalSigns
public import LastIterate.Panel.LocalHistory
public import LastIterate.Cross.BankHistory

/-! # Applying all-direction signs to the actual learner suffix after the lag draw -/
public section
namespace LastIterate.Panel
open Set Filter MeasureTheory ProbabilityTheory LastIterate.Signs
open scoped BigOperators RealInnerProductSpace
universe u

theorem suffixValue_terminal {E : Type*} [AddCommMonoid E] {n J j : ℕ} (hJ : J≤n) (hj : j≤J) (f : ℕ → E) :
    suffixValue (fun (i:Fin J) (_:Unit) ↦ f (n-J+i.val)) j () = ∑ l∈Finset.range j,f (n-j+l) := by
  classical
  rw [suffixValue,Finset.sum_filter,Fin.sum_univ_eq_sum_range (fun i ↦ if J-j ≤ i then f (n-J+i) else 0),← Finset.sum_filter]
  have he : (Finset.range J).filter (fun i ↦ J-j ≤ i) = Finset.Ico (J-j) J := by ext i; simp; omega
  rw [he,Finset.sum_Ico_eq_sum_range,show J-(J-j)=j by omega]
  apply Finset.sum_congr rfl
  intro l _; congr 1; omega

variable {Ω A G : Type*} {Z : Type u} [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z] [MeasurableSpace A]
    [NormedAddCommGroup G] [MeasurableSpace G] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z}
    [IsProbabilityMeasure μ] {H : Set G} {loss : G → Z → ℝ} {η : ℝ} {n d r : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

/-- A past-measurable family of centered scores, evaluated at the real
observations. The prefix may contain arbitrary earlier comparison choices,
but their selection does not use the independent lag row. -/
theorem sampled_suffix_signs (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z)
    {c C γ : ℝ} {Q : ℕ} (hsign : OneSidedSignConclusions.{u} c C γ Q)
    {s J : ℕ} (hs : s+J≤n) {K : Ω → Fin r → ℕ} (hK : Measurable K)
    (hind : Indep (MeasurableSpace.comap K inferInstance) (seed.field ⊔ ⨆ i:Fin n,mZ.comap (z i.val)) P)
    (hdate : ∀ᵐ ω ∂P,∃ t, 1≤t ∧ GeometricSchedule Q t (K ω) ∧ ∀ i,K ω i≤J)
    (U : Ω → A) (hU : Measurable[run.filtration (n-J)] U) (Y : A → Z → RowVector d)
    (hY : Measurable (Function.uncurry Y)) (hb : ∀ a, ∃ B:ℝ, ∀ z, ‖Y a z‖≤B)
    (hc : ∀ a,(∫z,Y a z ∂μ)=0) (hr : C*((d:ℝ)+1)≤r) :
    ∃ B : Set Ω, MeasurableSet[run.filtration n ⊔ MeasurableSpace.comap K inferInstance] B ∧
      CondSmall P (run.filtration s) B (Real.exp (-c*r)) ∧
      ∀ᵐ ω ∂P, ω∉B → ∀ v,
        γ*r ≤ weakPassCount (fun b ↦ ∑ l∈Finset.range (K ω b),Y (U ω) (z (n-K ω b+l) ω))
          v (scoreCap μ (Y (U ω)) v) := by
  let bank := MeasurableSpace.comap K inferInstance
  let : MeasurableSpace Ω := mΩ
  let run' := run.with_independent_bank hK.comap_le hind
  have ho (j) : run.filtration j ≤ run'.filtration j := sup_le_sup_right le_sup_left _
  have hkb (j) : bank ≤ run'.filtration j := le_sup_right.trans le_sup_left
  let S (ω:Ω) (i:Fin J) := z (n-J+i.val) ω
  have hJ : (n-J)+J≤n := by omega
  obtain ⟨hS,hi,hL⟩ := run'.fresh_block hJ
  let k (a : A × (Fin r → ℕ)) := a.2
  let Y' (a : A × (Fin r → ℕ)) := Y a.1
  have hY' : Measurable (Function.uncurry Y') := hY.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let U' (ω:Ω) := (U ω,K ω)
  have hK' : Measurable[bank] K := Measurable.of_comap_le le_rfl
  have hU' : Measurable[run'.filtration (n-J)] U' := (hU.mono (ho _) le_rfl).prodMk (hK'.mono (hkb _) le_rfl)
  let D := panelSignFailure μ Y' k J (γ*r)
  let B := {ω | (U' ω,S ω)∈D}
  have hd : MeasurableSet D := measurableSet_panelSignFailure hY' (fun a ↦ hb a.1) measurable_snd J _
  have hSi' (i:Fin J) : Measurable[run.filtration n] (fun ω ↦ S ω i) :=
    let a : Fin n := ⟨n-J+i.val,by omega⟩
    (run.sample_measurable_succ a).mono (run.filtration.mono (by dsimp [a]; omega)) le_rfl
  have hS' : Measurable[run.filtration n] S := by
    let : MeasurableSpace Ω := run.filtration n
    exact measurable_pi_iff.mpr hSi'
  have hmB : MeasurableSet[run.filtration n ⊔ bank] B :=
    (((hU.mono ((run.filtration.mono (Nat.sub_le ..)).trans le_sup_left) le_rfl).prodMk
      (hK'.mono le_sup_right le_rfl)).prodMk (hS'.mono le_sup_left le_rfl)) hd
  have hs' : CondSmall P (run'.filtration (n-J)) B (Real.exp (-c*r)) :=
    condExp_panelSignFailure (run'.filtration.le _) hsign hY' (fun a ↦ hb a.1) (fun a ↦ hc a.1)
      measurable_snd hU' hS hi hL hdate hr
  refine ⟨B,hmB,hs'.tower ((run.filtration.mono (by omega : s≤n-J)).trans (ho _)) (run'.filtration.le _),?_⟩
  filter_upwards [hdate] with ω hdω
  intro hω v
  obtain ⟨_,_,_,hvalid⟩ := hdω
  have he (i : Fin r) : suffixValue (fun j z ↦ Y' (U' ω) (z j)) (k (U' ω) i) (S ω) =
      ∑ l∈Finset.range (K ω i),Y (U ω) (z (n-K ω i+l) ω) :=
    suffixValue_terminal (by omega : J≤n) (hvalid i) (fun t ↦ Y (U ω) (z t ω))
  by_contra! hh
  apply hω
  exact ⟨v,by simpa only [he] using hh⟩

end LastIterate.Panel
