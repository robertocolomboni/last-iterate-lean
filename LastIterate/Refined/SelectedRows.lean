module
public import LastIterate.Refined.Cell
public import LastIterate.Refined.Locked
public import LastIterate.Cross.FromLocal

/-! Selected rows have exactly the retained low-risk points and the
ordered commitment at the next accepted forecast is genuinely certified. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Panel.Commit Real Panel Signs Cross
variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Set E} {F : E → ℝ} {m r : ℕ}

theorem finalRep_cert (g : (j : ℕ) → Data E (r+1) j → E) (hg : ∀j p,Certifies H F p (g j p))
    (τ : Fin m → Ω → ℕ) (A : Finset (Fin m)) (center : Fin m → ℕ → Ω → E)
    (row : Fin m → ℕ → Ω → Fin (r+1) → E) (x₀ : E) (terminal : Ω → E) (w : Ω) (k : Fin A.card) :
    let e := A.orderEmbOfFin rfl
    let rep := finalRep g τ A center row x₀ terminal w
    rep k.val∈convexHull ℝ (range (row (e k) (τ (e k) w) w)) ∧ ∀ hs : k.val+1<A.card,
      let a := e ⟨k.val+1,hs⟩
      Certifies H F (center a (τ a w) w,row (e k) (τ (e k) w) w,fun j : Fin k.val ↦ rep j.val) (rep k.val) := by
  intro e rep
  have he : rep k.val=g k.val
      ((if hj : k.val+1<A.card then (fun b ω ↦ center b (τ b ω) ω) (e ⟨k.val+1,hj⟩) else terminal) w,
        row (e k) (τ (e k) w) w,fun j : Fin k.val ↦ rep j.val) := by
    unfold rep finalRep compressedRep
    rw [repSeq]
    simp only [dite_eq_left k.2]
    rfl
  constructor
  · rw [he]
    exact (hg k.val ((if hj : k.val+1<A.card then (fun b ω ↦ center b (τ b ω) ω)
      (e ⟨k.val+1,hj⟩) else terminal) w,row (e k) (τ (e k) w) w,fun j : Fin k.val ↦ rep j.val)).1
  · intro hs a
    rw [he,dite_eq_left hs]
    exact hg _ _

variable {Z : Type*} [MeasurableSpace Z] [ProperSpace E] {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

theorem selected_row_range (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (x₀ : H)
    (W : ℕ → Ω → H) (n Q r s : ℕ) (L h : ℝ) (i : Fin m) (w : Ω × Bank m n r)
    (hvalid : ∀ b,stopT n Q r L s≤stageK m n r i.val (stopT n Q r L s) w b) :
    let t := stopT n Q r L s
    let K := stageK m n r i.val t w
    let V := forecastValue o hη W n s w.1
    let cap := optimalRisk H μ loss+η*V+η*(h/8)
    (∃ b,populationRisk μ loss (W (n-K b) w.1)≤cap) →
      range (protoRow o hη x₀ W m n Q r L h i s w)=
        {y | ∃ b,populationRisk μ loss (W (n-K b) w.1)≤cap ∧ (W (n-K b) w.1:E)=y} := by
  intro t K V cap hne
  let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n r → Ω)
  have hiff b : excessRisk H μ loss (W' (n-K b) w)/η≤forecastValue o hη W' n s w+h/8 ↔
      populationRisk μ loss (W (n-K b) w.1)≤cap := by
    rw [div_le_iff₀ hη]
    change populationRisk μ loss (W (n-K b) w.1)-optimalRisk H μ loss≤(V+h/8)*η ↔ _
    dsimp only [cap]
    constructor <;> intro hh <;> linarith only [hh]
  have he := filteredRow_exact o hη x₀ W' n s t (stageK m n r i.val t) h w hvalid
    (hne.imp (fun b ↦ (hiff b).mpr))
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨j,hj,heq⟩ := he ▸ (mem_range_self b : filteredRow o hη x₀ W' n s t _ h w b∈_)
    exact ⟨j,(hiff j).mp hj,congrArg Subtype.val heq⟩
  · rintro ⟨b,hb,rfl⟩
    have hh : W' (n-K b) w∈range (filteredRow o hη x₀ W' n s t (stageK m n r i.val t) h w) := by
      rw [he]
      exact ⟨b,(hiff b).mpr hb,rfl⟩
    obtain ⟨j,hj⟩ := hh
    exact ⟨j,congrArg Subtype.val hj⟩

end LastIterate.Refined
