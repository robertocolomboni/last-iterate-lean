module
public import LastIterate.OraclePanel.Kernel
public import LastIterate.Panel.LocalSuffix
/-! Condition the score event for each row, then mix with an independent
lag draw: only one exponential penalty, not a union over all possible rows. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped RealInnerProductSpace BigOperators
variable {Ω A : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace A] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k r n : ℕ}

theorem chosen_sign (F : Filtration ℕ mΩ) (X : ℕ → Ω → Packet d k) (U : Ω → A)
    (κ : Kernel A (Packet d k)) [IsMarkovKernel κ] {s J : ℕ} (hs : s+J≤n)
    (hU : Measurable[F (n-J)] U) (hX : ∀ i<J,Measurable[F (n-J+i+1)] (X (n-J+i)))
    (hκ : ∀ i<J,newLaw P F X (n-J+i)=ᵐ[P] fun w ↦ κ (U w))
    (u : Ω → Packet d k) (hu : Measurable[F (n-J)] u)
    (hLaw : ∀ᵐ w ∂P,LawSpec (κ (U w)) (u w).1 (u w).2)
    (K : Ω → Fin r → ℕ) (hK : Measurable K) (hind : Indep (F n) (MeasurableSpace.comap K inferInstance) P)
    {c C γ : ℝ} {Q : ℕ} (hsign : OneSidedSignConclusions.{0} c C γ Q)
    (hdate : ∀ᵐ w ∂P,∃ t,1≤t ∧ GeometricSchedule Q t (K w) ∧ ∀ i,K w i≤J)
    (hr : C*((d+k:ℕ)+1:ℝ)≤r) :
    ∃ B : Set Ω,MeasurableSet[F n ⊔ MeasurableSpace.comap K inferInstance] B ∧
      CondSmall P (F s) B (exp (-c*r)) ∧ ∀ᵐ w ∂P,w∉B → ∀ p β,(∀ i,0≤β i) →
        γ*r ≤ weakPassCount (fun b ↦ ∑ l∈Finset.range (K w b),
          centered (u w).1 (u w).2 (X (n-K w b+l) w)) (panelPack p β) (cap (u w).1 (u w).2 p β) := by
  classical
  let valid (z : Fin r → ℕ) := ∃ t,1≤t ∧ GeometricSchedule Q t z ∧ ∀ i,z i≤J
  let T := ((Finset.univ : Finset (Fin r → Fin (J+1))).image (fun a i ↦ (a i).val)).filter valid
  have hmem z (hz : valid z) : z∈T := by
    refine Finset.mem_filter.mpr ⟨?_,hz⟩
    obtain ⟨_,_,_,hb⟩ := hz
    exact Finset.mem_image.mpr ⟨(fun i ↦ ⟨z i,by have := hb i;omega⟩),Finset.mem_univ _,rfl⟩
  let E (z : Fin r → ℕ) := {w | ((u w,z),fun i : Fin J ↦ X (n-J+i.val) w)∈failure d k r J (γ*r)}
  have hpair z (hz:z∈T) : MeasurableSet[F n] (E z) ∧ CondSmall P (F s) (E z) (exp (-c*r)) := by
    have h := conditional_sign F X U κ hU hX hκ (fun w ↦ (u w,z)) (hu.prodMk measurable_const)
      hLaw hsign (.of_forall fun _ ↦ (Finset.mem_filter.mp hz).2) hr
    have he : n-J+J=n := by omega
    rw [he] at h
    exact ⟨h.1,h.2.tower (F.mono (by omega)) (F.le _)⟩
  let B := ⋃ z∈T,E z ∩ K ⁻¹' {z}
  have hm : Measurable[MeasurableSpace.comap K inferInstance] K := Measurable.of_comap_le le_rfl
  refine ⟨B,T.measurableSet_biUnion (fun z hz ↦
    ((show F n≤F n⊔MeasurableSpace.comap K inferInstance from le_sup_left) _ (hpair z hz).1).inter
      ((hm.mono le_sup_right le_rfl) (measurableSet_singleton _))),
    condSmall_independent_choice (F.mono (by omega)) (F.le n) T E (fun z hz ↦ (hpair z hz).1)
      (exp_pos _).le (fun z hz ↦ (hpair z hz).2) hK hind,?_⟩
  filter_upwards [hdate] with w hw
  intro hy p β hβ
  have hnot : w∉E (K w) := fun hh ↦ hy (Set.mem_iUnion.mpr ⟨K w,Set.mem_iUnion.mpr ⟨hmem _ hw,hh,rfl⟩⟩)
  have hh := all_weights hnot p β hβ
  obtain ⟨_,_,_,hJ⟩ := hw
  have he (b : Fin r) : blockScores (u w,K w) (fun i : Fin J ↦ X (n-J+i.val) w) b =
    ∑ l∈Finset.range (K w b),centered (u w).1 (u w).2 (X (n-K w b+l) w) :=
    suffixValue_terminal (by omega : J≤n) (hJ b) (fun t ↦ centered (u w).1 (u w).2 (X t w))
  rwa [funext he] at hh
end LastIterate.OraclePanel
