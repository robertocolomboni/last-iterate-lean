module
public import LastIterate.Dimension.Polyhedral
public import LastIterate.Panel.LocalScores
/-! Finite interpolation and the planar nonintegrable monotone field,
at exactly the three points of the manuscript. No stochastic hypothesis
or global potential is inferred from monotonicity alone. -/
@[expose] public section
namespace LastIterate.Panel
open Set Signs Dimension
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [Nonempty I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def interpolant (x g : I → E) (a : I → ℝ) : E → ℝ :=
  poly g (fun i ↦ a i-⟪g i,x i⟫)
theorem finite_interpolant (x g : I → E) (a : I → ℝ)
    (h : ∀ i j,a i+⟪g i,x j-x i⟫≤a j) :
    ConvexOn ℝ univ (interpolant x g a) ∧ ∀ i,interpolant x g a (x i)=a i ∧
      RelativeSupport univ (interpolant x g a) (x i) (g i) := by
  let c := fun i ↦ a i-⟪g i,x i⟫
  have es (i) (y : E) : score g c i y=a i+⟪g i,y-x i⟫ := by
    simp only [score,c,inner_sub_right];ring
  refine ⟨poly_convex g c,fun i ↦ ?_⟩
  have he : interpolant x g a (x i)=a i := le_antisymm
    (poly_le g c _ (fun j ↦ (es j _).le.trans (h j i)))
    (by change a i≤poly g c (x i);simpa only [es,sub_self,inner_zero_right,add_zero] using score_le g c i (x i))
  refine ⟨he,fun y _ ↦ ?_⟩
  rw [he,←es];exact score_le g c i y

noncomputable def xy (a b : ℝ) : RowVector 2 := WithLp.toLp 2 ![a,b]
noncomputable def quarterTurn (u : RowVector 2) : RowVector 2 := xy (-u 1) (u 0)
private theorem dot₂ (u v : RowVector 2) : ⟪u,v⟫=u 0*v 0+u 1*v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,mul_comm]
theorem quarterTurn_monotone (u v : RowVector 2) : 0≤⟪quarterTurn u-quarterTurn v,u-v⟫ := by
  rw [dot₂]
  change 0≤(-u 1- -v 1)*(u 0-v 0)+(u 0-v 0)*(u 1-v 1)
  linarith only [show (-u 1- -v 1)*(u 0-v 0)+(u 0-v 0)*(u 1-v 1)=0 by ring]
theorem quarterTurn_cycle :
    let x := xy 1 0
    let y := xy 0 1
    let z := xy 0 0
    ⟪quarterTurn x,y-x⟫+⟪quarterTurn y,z-y⟫+⟪quarterTurn z,x-z⟫=1 ∧
      ¬∃ F : RowVector 2 → ℝ,∀ p, RelativeSupport univ F p (quarterTurn p) := by
  intro x y z
  have hc : ⟪quarterTurn x,y-x⟫+⟪quarterTurn y,z-y⟫+⟪quarterTurn z,x-z⟫=1 := by
    simp only [dot₂];norm_num [x,y,z,quarterTurn,xy]
  refine ⟨hc,?_⟩;rintro ⟨F,h⟩
  linarith only [h x y (mem_univ y),h y z (mem_univ z),h z x (mem_univ x),hc]
end LastIterate.Panel
