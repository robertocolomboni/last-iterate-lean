module

public import LastIterate.Lower.WorstCase
public import LastIterate.MeasurableProx
import all LastIterate.Lower.WorstCase

/-! A law-blind measurable stationary exact sample-prox algorithm and its
canonical adapted finite run. No distribution or distribution-dependent
null set enters the construction of the update. -/

public section
namespace LastIterate.PublicProx
open WorstCase Set MeasureTheory

variable {d n : ℕ} {D G η : ℝ}

/-- A fixed internal extension of precisely the public on-domain loss.
No evaluation outside H is ever used by a constrained proximal problem. -/
noncomputable def extend (p : PublicInput d) (z : p.samples.carrier) (w : Ambient d) : ℝ := by
  classical
  exact if hw : w ∈ p.H then p.loss ⟨w,hw⟩ z else 0

theorem extend_on (p : PublicInput d) (z : p.samples.carrier) (w : p.H) :
    extend p z w = p.loss w z := by simp [extend,w.2]

/-- These tests are purely public: they never mention a sampling measure. -/
structure Good (p : PublicInput d) (G : ℝ) : Prop where
  closed : IsClosed p.H
  convex : Convex ℝ p.H
  measurable : Measurable (fun q : p.H × p.samples.carrier ↦ p.loss q.1 q.2)
  conv : ∀ z, ConvexOn ℝ p.H (extend p z)
  lip : ∀ z, LipschitzOnWith G.toNNReal (extend p z) p.H

theorem instance_good (I : Instance d D G) (hG : 0 ≤ G) : Good I.publicProblem.publicInput G := by
  let p := I.publicProblem
  have he (z) : EqOn (fun x ↦ p.loss x z) (extend p.publicInput z) p.H :=
    fun x hx ↦ (extend_on p.publicInput z ⟨x,hx⟩).symm
  refine ⟨I.closed,I.convex,I.data.joint_measurable,fun z ↦ (I.data.sample_convex z).congr (he z),?_⟩
  intro z
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x hx y hy
  rw [← he z hx,← he z hy]
  simpa only [dist_eq_norm,Real.norm_eq_abs,Real.coe_toNNReal G hG] using I.data.sample_lipschitz x hx y hy z

structure Update (p : PublicInput d) (η G : ℝ) where
  T : p.H × p.samples.carrier → p.H
  meas : Measurable T
  prox : Good p G → ∀ q, ProximalModelStep p.H η G q.1 (T q) (extend p q.2) (extend p q.2)

/-- A stationary update for every public input. On valid problems the exact
proximal solution is unique at every (current point, observation); a dummy
constant rule merely makes the learner total on invalid inputs. -/
noncomputable def stationary (p : PublicInput d) (hη : 0 < η) (hG : 0 ≤ G) : Update p η G := by
  classical
  by_cases h : Good p G
  · let M (q : p.H × p.samples.carrier) := extend p q.2
    have hm : Measurable (fun v : (p.H × p.samples.carrier) × p.H ↦ M v.1 v.2) := by
      simp only [M,extend_on]
      exact h.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have hx := exists_measurable_modelStep (G:=G) h.convex h.closed ⟨p.start,p.start.2⟩ M M Prod.fst measurable_fst hη hm
    let w := Classical.choose hx
    have hw := Classical.choose_spec hx
    refine ⟨w,hw.1,fun _ q ↦ (hw.2 q (h.conv q.2) (h.lip q.2).continuousOn.lowerSemicontinuousOn ?_).1⟩
    intro x hmem
    refine ⟨?_,le_rfl⟩
    have hb := (lipschitzOnWith_iff_dist_le_mul.mp (h.lip q.2)) q.1 q.1.2 x hmem
    rw [Real.coe_toNNReal G hG,Real.dist_eq,dist_comm,dist_eq_norm] at hb
    linarith only [(abs_le.mp hb).2]
  · exact ⟨fun _ ↦ p.start,measurable_const,fun h' ↦ (h h').elim⟩

theorem stationary_exact (p : PublicInput d) (hη : 0 < η) (hG : 0 ≤ G)
    (h : Good p G) (q : p.H × p.samples.carrier) :
    let y := (stationary p hη hG).T q
    IsExactProx p.H (extend p q.2) η q.1 y ∧
    ∀ v, IsExactProx p.H (extend p q.2) η q.1 v → v = (y : Ambient d) := by
  let y := (stationary p hη hG).T q
  have hy := (stationary p hη hG).prox h q
  have harg : IsExactProx p.H (extend p q.2) η q.1 y := ⟨hy.next_mem,hy.minimizes⟩
  exact ⟨harg,fun _ hv ↦ hv.unique harg hη (h.conv q.2)⟩

noncomputable def path (p : PublicInput d) (s : Seed) (hn : 0 < n) (T : Update p η G) :
    ℕ → Stream p s n → p.H
  | 0, _ => p.start
  | t+1, ω => T.T (path p s hn T t ω, observation p s hn t ω)

theorem path_adapted (p : PublicInput d) (s : Seed) (hn : 0 < n) (T : Update p η G) :
    ∀ t ≤ n, Measurable[sampleHistory (seedInfo p s n).field
      (fun j : Fin n ↦ p.samples.field.comap (coord p s j)) t] (path p s hn T t) := by
  let m (j : Fin n) := p.samples.field.comap (coord p s j)
  let F := sampleHistory (seedInfo p s n).field m
  intro t
  induction t with
  | zero => intro _; exact measurable_const
  | succ t ih =>
    intro ht
    let j : Fin n := ⟨t,by omega⟩
    have hmono : F t ≤ F (t+1) := by
      apply sup_le_sup_left
      apply iSup_mono
      intro i
      exact iSup_le fun h ↦ le_iSup_of_le (Nat.lt_succ_of_lt h) le_rfl
    have hZ : Measurable[F (t+1)] (observation p s hn t) := by
      rw [show observation p s hn t = coord p s j from observation_fin p s hn j]
      apply measurable_iff_comap_le.mpr
      exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le (Nat.lt_succ_self t) le_rfl))
    exact T.meas.comp (((ih (by omega)).mono hmono le_rfl).prodMk hZ)

noncomputable abbrev learner (s : Seed) (hn : 0 < n) (hη : 0 < η) (hG : 0 ≤ G) : Learner d n D G η :=
  fun p ↦ ⟨s,path p s hn (stationary p hη hG),path_adapted p s hn (stationary p hη hG)⟩

/-- The actual same learner satisfies (step) on all admissible hidden laws
and on every realization, not simply after choosing a law-dependent path. -/
theorem learner_admissible (s : Seed) (hn : 0 < n) (hη : 0 < η) (hG : 0 ≤ G) :
    Admissible (d:=d) (D:=D) (G:=G) (η:=η) hn (learner s hn hη hG) := by
  intro I
  refine ⟨ae_of_all _ (fun _ ↦ rfl), ae_of_all _ ?_⟩
  intro ω i _ u hu
  let p := I.publicProblem.publicInput
  let T := stationary p hη hG
  let v := path p s hn T i ω
  let z := observation p s hn i ω
  have hstep := one_step hη (T.prox (instance_good I hG) (v,z)) hu
  have hup : extend p z u = I.publicProblem.loss u z := extend_on p z ⟨u,hu⟩
  change 2*η*(extend p z v-extend p z u) ≤ _ at hstep
  rw [extend_on,hup] at hstep
  exact hstep

end LastIterate.PublicProx
