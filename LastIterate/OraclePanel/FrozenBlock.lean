module
public import LastIterate.OraclePanel.JointSign
public import LastIterate.Scalar.FiniteChain
/-! A *one-update* conditional law in the enlarged history induces the
full conditional product distribution of the actual future packet block.
The old field can be arbitrary; no unconditional independence of packets
or independence between packets and the learner's trajectory is assumed. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set MeasureTheory ProbabilityTheory Filter
variable {Ω A Z L : Type*} [mΩ : MeasurableSpace Ω] [mA : MeasurableSpace A] [mZ : MeasurableSpace Z] [mL : MeasurableSpace L]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure L} [IsProbabilityMeasure ρ]

/-- The defining conditional distribution identity against bounded
predictable tests. Its RHS is the same past-known law at every update.
Only a single new packet may occur on the left. -/
def Frozen (F : Filtration ℕ mΩ) (X : ℕ → Ω → Z) (U : Ω → A) (D : A → L → Z) (ρ : Measure L)
    (P : Measure Ω) (s N : ℕ) : Prop :=
  ∀ i<N,∀ f : Ω × Z → ℝ, Measurable[(F (s+i)).prod mZ] f → (∃ b,∀ z,‖f z‖≤b) →
  P[fun w ↦ f (w,X (s+i) w)|F (s+i)] =ᵐ[P] fun w ↦ ∫ u,f (w,D (U w) u) ∂ρ

omit mΩ mA mZ in
theorem law_last {j : ℕ} (f : (Fin (j+1) → L) → ℝ) (hf : Measurable f) {b : ℝ} (hb : ∀ z,‖f z‖≤b) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) ↦ L) (Fin.last j)
    (∫ v,f v ∂Measure.pi (fun _ ↦ ρ))=∫ v,∫ u,f (e.symm (u,v)) ∂ρ ∂Measure.pi (fun _ : Fin j ↦ ρ) := by
  intro e
  let g (q : L × (Fin j → L)) := f (e.symm q)
  have hi := Integrable.of_bound (μ:=ρ.prod (Measure.pi (fun _ : Fin j ↦ ρ))) (hf.comp e.symm.measurable).aestronglyMeasurable b
    (Eventually.of_forall fun q ↦ hb (e.symm q))
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (j+1) ↦ ρ) (Fin.last j)).integral_comp' g
  have hp : (fun z ↦ g (e z))=f := funext fun z ↦ by dsimp [g];rw [e.symm_apply_apply]
  change (∫ z, g (e z) ∂Measure.pi (fun _ ↦ ρ))=_ at he
  rw [hp] at he
  exact he.trans (integral_prod_symm _ hi)

omit mΩ mA mL in
theorem join_block {j : ℕ} (v : Fin (j+1) → Z) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) ↦ Z) (Fin.last j)
    e v=(v (Fin.last j),fun i : Fin j ↦ v i.castSucc) := by
  intro e;ext <;> simp [e,Fin.init]

theorem frozen_block (F : Filtration ℕ mΩ) (X : ℕ → Ω → Z) (U : Ω → A) (D : A → L → Z)
    (s N : ℕ) (hU : Measurable[F s] U) (hD : Measurable (Function.uncurry D))
    (hX : ∀ i<N, Measurable[F (s+i+1)] (X (s+i))) (hstep : Frozen F X U D ρ P s N)
    (j : ℕ) (hj : j≤N) (f : Ω × (Fin j → Z) → ℝ) (hf : Measurable[(F s).prod inferInstance] f)
    {b : ℝ} (hb : ∀ z,‖f z‖≤b) :
    P[fun w ↦ f (w,fun i ↦ X (s+i.val) w)|F s] =ᵐ[P]
      fun w ↦ ∫ v,f (w,fun i ↦ D (U w) (v i)) ∂Measure.pi (fun _ : Fin j ↦ ρ) := by
  induction j with
  | zero =>
    let B (w:Ω) := f (w,fun i ↦ Fin.elim0 i)
    have hm : Measurable[F s] B := hf.comp (measurable_id.prodMk measurable_const)
    have hi : Integrable B P := Integrable.of_bound (hm.mono (F.le s) le_rfl).aestronglyMeasurable b (.of_forall fun w ↦ hb _)
    have he (w:Ω) (v : Fin 0 → Z) : f (w,v)=B w := congrArg (fun a ↦ f (w,a)) (Subsingleton.elim ..)
    simp only [he,integral_const,probReal_univ,one_smul]; exact (congrFun (condExp_of_stronglyMeasurable (F.le s) hm.stronglyMeasurable hi)) |> Eventually.of_forall
  | succ j ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) ↦ Z) (Fin.last j)
    let e' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) ↦ L) (Fin.last j)
    let X₀ (w:Ω) (i:Fin j) := X (s+i.val) w
    let G (q : Ω × (Fin j → Z)) := ∫ u,f (q.1,e.symm (D (U q.1) u,q.2)) ∂ρ
    let φ (q : Ω × Z) := f (q.1,e.symm (q.2,X₀ q.1))
    have hG : Measurable[(F s).prod inferInstance] G := by
      let := F s
      have h : Measurable (fun q : (Ω × (Fin j → Z)) × L ↦ f (q.1.1,e.symm (D (U q.1.1) q.2,q.1.2))) :=
        hf.comp ((measurable_fst.comp measurable_fst).prodMk
          (e.symm.measurable.comp ((hD.comp ((hU.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)).prodMk (measurable_snd.comp measurable_fst))))
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    have hGb q : ‖G q‖≤b := by
      simpa only [integral_const,probReal_univ,one_smul] using norm_integral_le_of_norm_le
        (μ:=ρ) (f:=fun u ↦ f (q.1,e.symm (D (U q.1) u,q.2))) (integrable_const b) (.of_forall fun _ ↦ hb _)
    have hG' := ih (by omega) G hG hGb
    have hφ : Measurable[(F (s+j)).prod mZ] φ := by
      let := F (s+j)
      have hId : @Measurable Ω Ω (F (s+j)) (F s) id := Measurable.of_comap_le (by simpa using F.mono (Nat.le_add_right s j))
      have hvec : Measurable[F (s+j)] X₀ := measurable_pi_iff.mpr fun i ↦
        (hX i.val (by omega)).mono (F.mono (by omega)) le_rfl
      exact hf.comp ((hId.comp measurable_fst).prodMk (e.symm.measurable.comp (measurable_snd.prodMk (hvec.comp measurable_fst))))
    have hstep' := hstep j (by omega) φ hφ ⟨b, fun q ↦ hb _⟩
    have heq w : φ (w,X (s+j) w)=f (w,fun i ↦ X (s+i.val) w) := by
      change f (w,e.symm (X (s+j) w,X₀ w))=_
      have hh := join_block (fun i : Fin (j+1) ↦ X (s+i.val) w)
      change e _=(X (s+j) w,X₀ w) at hh
      rw [←hh,e.symm_apply_apply]
    simp_rw [heq] at hstep'
    change P[fun w ↦ f (w,fun i ↦ X (s+i.val) w)|F (s+j)] =ᵐ[P] (fun w ↦ G (w,X₀ w)) at hstep'
    have ht := condExp_condExp_of_le (μ:=P) (f:=fun w ↦ f (w,fun i ↦ X (s+i.val) w)) (F.mono (Nat.le_add_right s j)) (F.le (s+j))
    have hres := ht.symm.trans ((condExp_congr_ae (m:=F s) hstep').trans hG')
    filter_upwards [hres] with w hw
    rw [hw]
    let T (v : Fin (j+1) → L) := f (w,fun i ↦ D (U w) (v i))
    have hme : Measurable T := by
      apply hf.comp (measurable_const.prodMk (measurable_pi_iff.mpr fun i ↦ (hD.comp measurable_prodMk_left).comp (measurable_pi_apply i)))
    have he := law_last (ρ:=ρ) T hme (fun _ ↦ hb _)
    refine Eq.trans ?_ he.symm
    apply integral_congr_ae;filter_upwards with v
    apply integral_congr_ae;filter_upwards with u
    change f (w,e.symm (D (U w) u,fun i ↦ D (U w) (v i)))=T (e'.symm (u,v))
    congr 1
    apply congrArg (Prod.mk w)
    apply e.injective
    rw [e.apply_symm_apply,join_block]
    have eu := e'.apply_symm_apply (u,v)
    rw [join_block] at eu
    apply Prod.ext
    · exact congrArg (D (U w)) (congrArg Prod.fst eu).symm
    · funext i; exact congrArg (D (U w)) (congrFun (congrArg Prod.snd eu) i).symm
end LastIterate.OraclePanel
