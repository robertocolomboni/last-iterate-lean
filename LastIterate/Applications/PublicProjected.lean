module
public import LastIterate.Applications.PublicSlope
import all LastIterate.Lower.PublicProx
import all LastIterate.Lower.WorstCase

/-! Nonvacuity of the projected-SGD method family: one jointly measurable
bounded supporting selection and one projection rule simultaneously for all
sampling laws. The rates themselves do not assume this particular choice. -/
@[expose] public section
namespace LastIterate.ClassicalSteps
open Set MeasureTheory WorstCase PublicProx
open scoped RealInnerProductSpace
variable {d n : ℕ} {D G η : ℝ}
theorem projected_kernel (p : PublicInput d) (hη : 0<η) (hG : 0≤G) :
    ∃ T : p.H × p.samples.carrier → p.H,Measurable T ∧ ∀ (_ : Good p G) q,
      ProjectedAt p.H (extend p q.2) q.1 (T q) η G := by
  classical
  by_cases hp : Good p G
  · obtain ⟨g,hm,hs⟩ := public_slope p hG hp
    let M (q : p.H × p.samples.carrier) := plane (extend p q.2) q.1 (g q)
    have hm' : Measurable (fun v : (p.H × p.samples.carrier) × p.H ↦ M v.1 v.2) := by
      change Measurable (fun v : (p.H × p.samples.carrier) × p.H ↦
        extend p v.1.2 v.1.1+⟪g v.1,(v.2:Ambient d)-(v.1.1:Ambient d)⟫)
      simp only [extend_on]
      have hh : Continuous (fun a : Ambient d × Ambient d ↦ ⟪a.1,a.2⟫) := continuous_fst.inner continuous_snd
      exact (hp.measurable.comp measurable_fst).add (hh.measurable.comp ((hm.comp measurable_fst).prodMk
        ((measurable_subtype_coe.comp measurable_snd).sub (measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)))))
    obtain ⟨T,hmT,hT⟩ := exists_measurable_modelStep (G:=G) hp.convex hp.closed ⟨p.start,p.start.2⟩
      M (fun q ↦ extend p q.2) Prod.fst measurable_fst hη hm'
    refine ⟨T,hmT,fun _ q ↦ ⟨g q,(hs q).1,(hs q).2,?_⟩⟩
    have hcont : Continuous (M q) := continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))
    exact (projected_iff hη).mpr ((hT q (plane_convex hp.convex) hcont.continuousOn.lowerSemicontinuousOn
      (sandwich (hs q).1 (fun v hv ↦ ⟨le_rfl,(hs q).2 v hv⟩))).1.minimizes)
  · exact ⟨fun _ ↦ p.start,measurable_const,fun h ↦ (hp h).elim⟩

noncomputable def pathOf (p : PublicInput d) (s : Seed) (hn : 0<n) (T : p.H × p.samples.carrier → p.H) :
    ℕ → Stream p s n → p.H
  | 0, _ => p.start
  | t+1, w => T (pathOf p s hn T t w,observation p s hn t w)
theorem pathOf_adapted (p : PublicInput d) (s : Seed) (hn : 0<n) {T : p.H × p.samples.carrier → p.H}
    (hT : Measurable T) : ∀ t≤n,Measurable[sampleHistory (seedInfo p s n).field
      (fun j : Fin n ↦ p.samples.field.comap (coord p s j)) t] (pathOf p s hn T t) := by
  let m (j : Fin n) := p.samples.field.comap (coord p s j)
  let F := sampleHistory (seedInfo p s n).field m
  intro t
  induction t with
  | zero => intro _; exact measurable_const
  | succ t ih =>
    intro ht; let j : Fin n := ⟨t,by omega⟩
    have hmono : F t≤F (t+1) := by
      apply sup_le_sup_left; apply iSup_mono; intro i
      exact iSup_le fun h ↦ le_iSup_of_le (Nat.lt_succ_of_lt h) le_rfl
    have hz : Measurable[F (t+1)] (observation p s hn t) := by
      rw [show observation p s hn t=coord p s j from observation_fin p s hn j]
      apply measurable_iff_comap_le.mpr
      exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le (Nat.lt_succ_self t) le_rfl))
    exact hT.comp (((ih (by omega)).mono hmono le_rfl).prodMk hz)
theorem public_projected (s : Seed) (hn : 0<n) (hη : 0<η) (hG : 0≤G) :
    ∃ A : Learner d n D G η, ClassicalRun (D:=D) (G:=G) (η:=η) false hn A := by
  choose T hT hσ using fun p : PublicInput d ↦ projected_kernel p hη hG
  let A : Learner d n D G η := fun p ↦ ⟨s,pathOf p s hn (T p),pathOf_adapted p s hn (hT p)⟩
  refine ⟨A,fun I ↦ ⟨ae_of_all _ (fun _ ↦ rfl),ae_of_all _ ?_⟩⟩
  intro w i _
  let p := I.publicProblem.publicInput
  let x := pathOf p s hn (T p) i w
  let z := observation p s hn i w
  obtain ⟨g,hg,hs,hM⟩ := hσ p (instance_good I hG) (x,z)
  change ProjectedAt p.H (fun v ↦ I.publicProblem.loss v z) x (T p (x,z)) η G
  refine ⟨g,hg,?_,hM⟩
  intro v hv
  have hh := hs v hv
  change extend p z x+_≤extend p z v at hh
  rw [extend_on p z x,extend_on p z ⟨v,hv⟩] at hh
  exact hh
end LastIterate.ClassicalSteps
