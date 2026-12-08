module

public import LastIterate.Cross.GeometryAssembly
public import LastIterate.Cross.StageSuccess

/-! The local simultaneous comparison applies at every point of the
older hull, with coefficient one on the chord norm. The risk count is
strict, so the retained list is genuinely nonempty even when γ=1. -/

public section
namespace LastIterate.Cross
open Set Real MeasureTheory Signs Panel Panel.Commit
open scoped RealInnerProductSpace

variable {d k r : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ}
    {η γ C v u base h : ℝ} {x : H} {K : Fin r → ℕ} {w : Fin k → H} {a : Fin r → H}

theorem local_exists_candidate (hη : 0<η) (hγ : γ≤1) (hcap : C*(v+u)/γ≤h/8)
    (hl : LocalConclusions F η γ C v u base x K w a) : ∃ b,F (a b)≤base+η*(h/8) := by
  classical
  obtain ⟨hcount,_⟩ := hl
  have hp : 0<((Finset.univ.filter fun i:Fin r ↦ F (a i)≤base+η*(C*(v+u)/γ)).card:ℝ) :=
    (mul_nonneg (sub_nonneg.mpr hγ) (Nat.cast_nonneg r)).trans_lt hcount
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨b,(Finset.mem_filter.mp hb).2.trans (add_le_add_right (mul_le_mul_of_nonneg_left hcap hη.le) _)⟩

theorem local_hull_chord (hη : 0<η) (hcap : C*(v+u)/γ≤h/8)
    (hl : LocalConclusions F η γ C v u base x K w a)
    (hold : ∀ j,F (w j)≤base-η*(v+C*u)) (y : RowVector d)
    (hy : y∈convexHull ℝ (range (fun j ↦ (w j : RowVector d)))) :
    ∃ b,F (a b)≤base+η*(h/8) ∧ ⟪(x:RowVector d)-y,(x:RowVector d)-a b⟫≤η*‖(x:RowVector d)-y‖ := by
  rw [← bary_range] at hy
  obtain ⟨β,rfl⟩ := hy
  have hbar : ∑ j,β.val j*F (w j)≤base-η*(v+C*u) := by
    calc _ ≤ ∑ j,β.val j*(base-η*(v+C*u)) := Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hold j) (β.2.1 j))
         _ = _ := by rw [← Finset.sum_mul,β.2.2,one_mul]
  obtain ⟨b,hr,hb⟩ := hl.2 β.val β.2.1 β.2.2 hbar
  refine ⟨b,hr.trans (add_le_add_right (mul_le_mul_of_nonneg_left hcap hη.le) _),hb.trans ?_⟩
  apply add_le_of_nonpos_right
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hη.le (Nat.cast_nonneg _)) (by linarith only [hbar])

variable {Ω Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {loss : RowVector d → Z → ℝ}

theorem real_row_range (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (x₀ : H)
    (W : ℕ → Ω → H) (m n Q r j s : ℕ) (L h : ℝ) (w : Ω × Bank m n r)
    (hv : ∀ b,stageT n Q r L s≤stageK m n r j (stageT n Q r L s) w b)
    (hne : ∃ b,populationRisk μ loss (W (n-stageK m n r j (stageT n Q r L s) w b) w.1)
      ≤optimalRisk H μ loss+η*forecastValue o hη W n s w.1+η*(h/8)) :
    let K := stageK m n r j (stageT n Q r L s) w
    let cap := optimalRisk H μ loss+η*forecastValue o hη W n s w.1+η*(h/8)
    range (stageRecord o hη x₀ W m n Q r j s L h w) =
      {y | ∃ b,populationRisk μ loss (W (n-K b) w.1)≤cap ∧ (W (n-K b) w.1:RowVector d)=y} := by
  intro K cap
  let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n r → Ω)
  have hiff b : excessRisk H μ loss (W' (n-K b) w)/η≤forecastValue o hη W' n s w+h/8 ↔
      populationRisk μ loss (W (n-K b) w.1)≤cap := by
    rw [div_le_iff₀ hη]
    change populationRisk μ loss (W (n-K b) w.1)-optimalRisk H μ loss≤(forecastValue o hη W n s w.1+h/8)*η ↔ _
    dsimp only [cap]
    constructor <;> intro hh <;> linarith only [hh]
  have hr := filteredRow_exact o hη x₀ W' n s (stageT n Q r L s)
    (stageK m n r j (stageT n Q r L s)) h w hv (hne.imp (fun b ↦ (hiff b).mpr))
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨b',hb',he⟩ := hr ▸ (mem_range_self b : filteredRow o hη x₀ W' n s (stageT n Q r L s) _ h w b∈_)
    exact ⟨b',(hiff b').mp hb',congrArg Subtype.val he⟩
  · rintro ⟨b,hb,rfl⟩
    have hh : W' (n-K b) w ∈ range (filteredRow o hη x₀ W' n s (stageT n Q r L s)
        (stageK m n r j (stageT n Q r L s)) h w) := by
      rw [hr];exact ⟨b,(hiff b).mpr hb,rfl⟩
    obtain ⟨b',he⟩ := hh
    exact ⟨b',congrArg Subtype.val he⟩

end LastIterate.Cross

