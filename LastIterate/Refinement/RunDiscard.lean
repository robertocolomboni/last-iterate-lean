module
public import LastIterate.Refinement.ConditionalDiscard
public import LastIterate.Refinement.OpeningFourths
public import LastIterate.Refinement.IntervalGaps
/-! Local discard cost of the actual scaled learner, values of the
terminal Moreau envelope, original donor v_M and receiver y_N. -/
public section
namespace LastIterate.Refinement
open Real Set MeasureTheory Filter
open scoped RealInnerProductSpace
variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} {d n : ℕ} {H K : Set (Euc d)} {f : Euc d → ℝ} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem envelopeDiff_memLp (o : ProxObjective K f) (hLip : ∀ x∈K,∀ y∈K,|f x-f y|≤‖x-y‖)
    {x : Ω → Euc d} (hm : Measurable x) (hx : ∀ w,x w∈K) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    MemLp (fun w ↦ envelopeAt o (x w) a-envelopeAt o (x w) b) 2 P := by
  have hb := ha.trans_le hab
  simp only [envelopeAt,dite_eq_left ha,dite_eq_left hb]
  apply (memLp_const b).mono' (((moreau_continuous o ha).measurable.comp hm).sub
    ((moreau_continuous o hb).measurable.comp hm)).aestronglyMeasurable
  apply Eventually.of_forall; intro w
  change ‖moreau o a ha (x w)-moreau o b hb (x w)‖≤b
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (moreau_antitone o ha hab (x w)))]
  linarith only [(moreau_gap o hLip ha (hx w)).2,(moreau_gap o hLip hb (hx w)).1]

@[expose] noncomputable def discardFactor (L : ℝ) : ℝ := 8*sqrt (max 1 L)*sqrt (16*L+8*(80+16*L))
@[expose] noncomputable def badLoss (o : ProxObjective K f) (G : Filtration ℕ mΩ) (P : Measure Ω)
    (X : ℕ → Ω → Euc d) (n R N : ℕ) : Ω → ℝ :=
  if N*R^2≤n then
    (badPair R (lagVector X n (N*R^2)) (lagResidual G P X n N)).indicator
      (fun w ↦ envelopeAt o (X n w) ((N:ℝ)/8)-envelopeAt o (X n w) ((N*R^2:ℕ)/8:ℝ))
  else 0

theorem run_discard_local (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (hη : 0<η)
    (o : ProxObjective K f) (hLip : ∀ x∈K,∀ y∈K,|f x-f y|≤‖x-y‖)
    (rec : ℕ → MeasurableSpace Ω) (hrec : ∀ s,rec s≤mΩ) (hx : ∀ w,scaledPath η W n w∈K)
    {s N R : ℕ} (hp : 0<N) (hR : 2≤R) (hs : s+N*R^2≤n) (E : Set Ω) (L : ℝ) (hL : 0≤L) :
    let G := recordFiltration run.filtration rec hrec
    let X := scaledPath η W
    (∀ j,0<j → j≤N*R^2 → Integrable (fun w ↦ (rowRadius o X n j w)^4/(j:ℝ)^2) P) →
    (∀ j,0<j → j≤N*R^2 → ∀ᵐ w ∂P,w∈E → P[fun v ↦ (rowRadius o X n j v)^4/(j:ℝ)^2 | G s] w≤L) →
    ∀ᵐ w ∂P,w∈E → P[badLoss o G P X n R N | G s] w ≤ discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2 := by
  intro G X hRi hrad
  let M := N*R^2
  have hRR : 0<R := by omega
  have hRR' : (2:ℝ)≤R := by exact_mod_cast hR
  have hM : 0<M := Nat.mul_pos hp (pow_pos hRR _)
  have hNM : N≤M := Nat.le_mul_of_pos_right N (pow_pos hRR _)
  have hm : M≤n := by dsimp [M]; omega
  have hsm : s+M≤n := hs
  have hsn : s+N≤n := by omega
  have hX : Measurable (X n) := (scaledPath_adapted run rec hrec le_rfl).mono (G.le n) le_rfl
  let v := lagVector X n M
  let y := lagResidual G P X n N
  let a := (N:ℝ)/8
  let b := (M:ℝ)/8
  let D w := envelopeAt o (X n w) a-envelopeAt o (X n w) b
  have ha : 0<a := by dsimp [a]; positivity
  have hab : a≤b := by dsimp [a,b]; gcongr
  have hb : 0<b := ha.trans_le hab
  have hD : MemLp D 2 P := envelopeDiff_memLp o hLip hX hx ha hab
  let T := 16*L+8*(80+16*L)
  let u := 8*log (2*(R:ℝ))*sqrt (max 1 L)
  have hT : 0<T := by dsimp [T]; positivity
  have hu : 0<u := by
    have : 0<log (2*(R:ℝ)) := log_pos (by linarith)
    dsimp [u]; positivity
  obtain ⟨hv,_,hvm⟩ := opening_fourths run hη o rec hrec hM hsm E L (hRi M hM le_rfl) (hrad M hM le_rfl)
  obtain ⟨_,hy,hym⟩ := opening_fourths run hη o rec hrec hp hsn E L (hRi N hp hNM) (hrad N hp hNM)
  have h4 : ∀ᵐ w ∂P,w∈E → P[fun t ↦ ‖v t‖^4+‖y t‖^4 | G s] w≤T := by
    filter_upwards [hvm,hym,condExp_add hv hy (G s)] with w h1 h2 e
    intro he
    exact (le_of_eq e).trans (add_le_add (h1 he).1 (h2 he).2)
  have hgap : b≤8*(R:ℝ)^2*a := by
    dsimp [a,b,M]; push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg N (α:=ℝ)) (sq_nonneg (R:ℝ))]
  have hbk : b≤M := by dsimp [b]; linarith only [Nat.cast_nonneg M (α:=ℝ)]
  obtain ⟨_,hg⟩ := log_grid_gap_moment o hLip X hm hX hx (G.le s) E L hRi hrad hRR' ha hab hbk hgap
  have h2 : ∀ᵐ w ∂P,w∈E → P[fun t ↦ (D t)^2 | G s] w≤u^2 := by
    have he : u^2=64*log (2*(R:ℝ))^2*max 1 L := by dsimp [u]; rw [mul_pow,sq_sqrt (by positivity)]; ring
    rw [he]; simpa only [D,envelopeAt,dite_eq_left ha,dite_eq_left hb] using hg
  have hh := conditional_discard (Nat.cast_pos.mpr hRR) hT hu (run_row_measurable run hη rec hrec hm).1
    (run_row_measurable run hη rec hrec (hNM.trans hm)).2.2 (hv.add hy) hD (G s) E h4 h2
  have he : badLoss o G P X n R N=(badPair R v y).indicator D := ite_eq_left hm
  rw [he]
  have eq : u*sqrt T/(R:ℝ)^2=discardFactor L*log (2*(R:ℝ))/(R:ℝ)^2 := by dsimp [u,T,discardFactor]; ring
  rwa [←eq]
end LastIterate.Refinement
