module

public import LastIterate.Cross.Representatives
public import LastIterate.Panel.CrossingGeometry

/-! The final hull uses a true optimizer at the terminal point, while
the earlier representatives are locked at their commitment dates. -/

public section
namespace LastIterate.Cross
open Set Real MeasureTheory Panel Panel.Commit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Set E} {F : E → ℝ}

theorem risk_hull {U : Set E} (hF : ConvexOn ℝ H F) {c : ℝ}
    (hU : ∀ y∈U,y∈H ∧ F y≤c) : ∀ y∈convexHull ℝ U,y∈H ∧ F y≤c :=
  fun _ hy ↦ convexHull_min (t := {y∈H | F y≤c}) hU (hF.convex_le _) hy

theorem older_hull_risk {k m : ℕ} {Fstar η h v a b fq : ℝ} (hF : ConvexOn ℝ H F)
    (hη : 0<η) (gap : a+h≤b) (room : 2+v+h/8≤h/2) (hforecast : b-v≤(fq-Fstar)/η)
    (R : Fin k → E) (U : Fin m → E)
    (hR : ∀ i,R i∈H ∧ F (R i)≤Fstar+η*(a+2+h/8))
    (hU : ∀ i,U i∈H ∧ F (U i)≤Fstar+η*(a+2+h/8)) :
    ∀ y∈convexHull ℝ (range R) ∪ range U, F y≤fq-η*h/2 := by
  have hh : Fstar+η*(a+2+h/8)≤fq-η*h/2 := by
    have he := (le_div_iff₀ hη).mp hforecast
    have hl : a+2+h/8≤b-v-h/2 := by linarith only [gap,room]
    nlinarith only [he,mul_le_mul_of_nonneg_left hl hη.le]
  rintro y (hy|⟨i,rfl⟩)
  · exact ((risk_hull (U := range R) hF (fun _ ⟨i,hi⟩ ↦ hi ▸ hR i) y hy).2).trans hh
  · exact (hU i).2.trans hh

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- An optimizer of the actual terminal chord-score infimum, not just
a point attaining the coarser 2/L bound. Empty previous hull is allowed. -/
theorem exists_terminal_minimizer {r m : ℕ} (x : E) (R : Fin (r+1) → E) (U : Fin m → E)
    (hR : x∉convexHull ℝ (range R)) (hU : x∉convexHull ℝ (range U)) :
    ∃ w∈convexHull ℝ (range R), score (convexHull ℝ (range U)) x w =
      sInf (score (convexHull ℝ (range U)) x '' convexHull ℝ (range R)) := by
  obtain ⟨γ,_,hopt,_⟩ := weights_choice (E := E) (m := m) (0 : Fin (r+1))
  let p : Data E (r+1) m := (x,R,U)
  let w := bary R (γ p)
  have hw : w∈convexHull ℝ (range R) := bary_mem R (γ p)
  refine ⟨w,hw,?_⟩
  by_cases hm : 0<m
  · have hgood : p∈good := ⟨⟨hm,hR⟩,hU⟩
    have hmin : ∀ y∈convexHull ℝ (range R), score (convexHull ℝ (range U)) x w ≤
        score (convexHull ℝ (range U)) x y := hopt p hgood
    have hh : IsLeast (score (convexHull ℝ (range U)) x '' convexHull ℝ (range R)) (score (convexHull ℝ (range U)) x w) :=
      ⟨mem_image_of_mem _ hw,fun y ⟨a,ha,he⟩ ↦ he ▸ hmin a ha⟩
    exact hh.csInf_eq.symm
  · have he : m=0 := by omega
    subst m
    have hnull : convexHull ℝ (range U)=∅ := by simp
    have hh : IsLeast (score (convexHull ℝ (range U)) x '' convexHull ℝ (range R)) (score (convexHull ℝ (range U)) x w) :=
      ⟨mem_image_of_mem _ hw,fun y ⟨a,_,he⟩ ↦ he ▸ (by rw [hnull];simp [score])⟩
    exact hh.csInf_eq.symm

end LastIterate.Cross
