module
public import LastIterate.Refined.AcceptedCount
public import LastIterate.Refined.LevelCharge

/-! All ordinary crossings are covered by permanent records. A small
record is accepted by the actual low-risk candidate test; all remaining
crossings pay out of the actual terminal envelope drops. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory Real Panel Signs Panel.Commit Cross Refinement
variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {d n r Q : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {η : ℝ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

theorem charge_path (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (hH : Convex ℝ H) (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d)
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    {L h z α C γ u : ℝ} (hd : 0<d) (hQ : 0<Q) (hL : 1≤L) (hk : cutoff n Q (r+1) L<n)
    (he : h=L/((20*d:ℕ)+1)) (hα : 0<α) (hα' : α≤1/8)
    (w : Ω × Bank (20*d) n (r+1)) :
    let m := 20*d
    let c := n-cutoff n Q (r+1) L
    let W' := fun a ↦ W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let τ := ordinaryTimes o hη W' n m c L h
    let V a := forecastValue o hη W n a w.1
    let level (i : Fin m) := 2*L+(i.val+1:ℝ)*h
    let v := α*h
    let B := 4*(exp 1*4380000)*sqrt u
    let R := actual_stage_run run hQ m (r+1) 0
    let J := activeRecords R p o hη m hQ hL hk h z
    (∀ i,τ i w≤c ∧ w∈stageOK o hη W' n c z 0 (τ i w)) →
    (∀ i,V (τ i w)∈Icc (level i) (level i+2)) →
    (∀ i s, s≤c → w∈levelOpen o hη W' n Q (r+1) c L h z i s →
      cellGood g o hη x₀ W hH hg n Q c L h z v u C γ i s w) →
    (∀ (i : Fin m) s, s≤c → ∀ b,stopT n Q (r+1) L s≤stageK m n (r+1) i.val (stopT n Q (r+1) L s) w b) →
    1≤B → 8*B^2≤h → 2/L+16*B^2/h≤1/(4*sqrt d) → 2+h/8≤L/2 → 2+v+h/8≤h/2 →
    C*(v+u)/γ≤h/8 → γ≤1 → 2+h/8+v+C*u≤h →
    optimalRisk H μ loss+η*(4*L)<populationRisk μ loss (W n w.1) →
    α*L/10≤J.energy (terminalEnvelope o hη W' n) w := by
  classical
  intro m c W' τ V level v B R J hhit hV hgood hvalid hB hsiz hroom hsep hvar hcap hγ hprior hx
  have hL₀ : 0<L := by linarith
  have hh : 0<h := he ▸ (by positivity)
  have hspace : 2+α*h<h := by change 2+α*h+h/8≤h/2 at hvar;linarith
  have hgap (i j : Fin m) (hij : i<j) : level i+h≤level j := by
    have hle : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from hij)
    dsimp only [level]; nlinarith only [mul_le_mul_of_nonneg_right hle hh.le]
  have mono : Monotone (fun i ↦ τ i w) := by
    intro i j hij
    apply firstCross_mono
    gcongr
    exact_mod_cast hij
  have strict : StrictMono (fun i ↦ τ i w) := by
    intro i j hij
    apply lt_of_le_of_ne (mono hij.le)
    intro heq
    change τ i w=τ j w at heq
    have htop := (hV i).2
    rw [heq] at htop
    linarith only [htop,(hV j).1,hgap i j hij,hspace,mul_pos hα hh]
  have hlvl (i : Fin m) : level i≤3*L := by
    have hle : (i.val:ℝ)+1≤(m:ℝ)+1 := by exact_mod_cast (Nat.succ_le_succ i.2.le)
    have heq : ((m:ℝ)+1)*h=L := by dsimp only [m];rw [he]; field_simp
    dsimp only [level]; linarith only [mul_le_mul_of_nonneg_right hle hh.le,heq]
  let t := stopT n Q (r+1) L
  let close (s:ℕ) := n-t s
  let I := opening n (hits τ c) (stageOK o hη W' n c z 0) close
  let S := J.dates w
  let E s := J.energyAt (terminalEnvelope o hη W' n) s w
  let Δ s := forecastVariation o hη W n s (n-s-t s) w.1
  have hex s := activeRecords_exact (m := m) (h := h) (z := z) R p o hη hQ hL hk s (t s) (stopJ n L s) w
  have hmem {s} : s∈S ↔ w∈I s := by
    constructor
    · intro hs
      have hx' := (Finset.mem_filter.mp hs).2
      change (J.pick s w).isSome=true at hx'
      obtain ⟨⟨l,k⟩,hh⟩ := Option.isSome_iff_exists.mp hx'
      exact ((activeRecords_exact R p o hη hQ hL hk s l k w).mp hh).1
    · intro hs;exact J.in_dates ((hex s).mpr ⟨hs,rfl,rfl⟩)
  have hsrc {s} (hs : s∈S) : s≤c ∧ ∃i,τ i w=s := (hmem.mp hs).2.1
  have hΔ {s} (hs : s∈S) : 0≤E s ∧ Δ s≤v/4+E s := by
    obtain ⟨hs',i,hi⟩ := hsrc hs
    have hd := hgood i s hs' ⟨hi,hmem.mp hs⟩
    have hJ := stop_room hQ hL hk hs'
    have heq : E s=terminalEnvelope o hη W n (t s) w.1-terminalEnvelope o hη W n (stopJ n L s) w.1 := by
      unfold E IntervalRecords.energyAt
      rw [(hex s).mpr ⟨hmem.mp hs,rfl,rfl⟩];rfl
    rw [heq]
    exact ⟨sub_nonneg.mpr (terminalEnvelope_antitone o hη W n hJ.1 hJ.2.1 w.1),hd.1⟩
  have hcount := retained_count p o hη hH g hg hQ hL hh hk w level hlvl hgap hV strict hgood
    hvalid hB hsiz hroom hsep hvar hcap hγ hprior hx
  let A := retained o hη W n m Q (r+1) c L h z v w
  have hsub : S.filter (fun s ↦ Δ s≤v)⊆A.image (fun i ↦ τ i w) := by
    intro s hs
    obtain ⟨hs₀,hs₁⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs',i,hi⟩ := hsrc hs₀
    have hop : w∈levelOpen o hη W' n Q (r+1) c L h z i s := ⟨hi,hmem.mp hs₀⟩
    have hloc := (hgood i s hs' hop).2.2.2 hs₁
    obtain ⟨b,hb⟩ := local_exists_candidate hη hγ hcap hloc
    apply Finset.mem_image.mpr
    refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hi⟩
    change τ i w≤c ∧ w∈acceptCell o hη W' n Q (r+1) c L h z v (fun i : Fin m ↦ stageK m n (r+1) i.val) i (τ i w)
    rw [hi]
    refine ⟨hs',⟨⟨hop,hs₁⟩,mem_iUnion.mpr ⟨b,?_⟩⟩⟩
    change excessRisk H μ loss (W (n-max (t s) (stageK m n (r+1) i.val (t s) w b)) w.1)/η≤V s+h/8
    rw [max_eq_right (hvalid i s hs' b),div_le_iff₀ hη]
    unfold excessRisk
    change populationRisk μ loss _≤optimalRisk H μ loss+η*V s+η*(h/8) at hb
    linarith only [hb]
  apply level_charge hd hL₀ he hα hα' hspace (fun i ↦ τ i w) V mono hV S close E Δ
  · intro s hs;exact (hsrc hs).2
  · intro i
    obtain ⟨s,hs,hop,hclose⟩ := covered_by_opening (n := n) (close := close) (hit := hits τ c)
      (good := stageOK o hη W' n c z 0) (show w∈hits τ c (τ i w) from ⟨(hhit i).1,i,rfl⟩)
      (fun _ _ ⟨_,j,hj⟩ ↦ hj ▸ (hhit j).2)
    refine ⟨s,hmem.mpr hop,hs,?_⟩
    rwa [max_eq_right (stop_room hQ hL hk hop.2.1.1).2.2.2.2.1] at hclose
  · exact fun _ hs ↦ hΔ hs
  · exact fun _ s _ hs hc ↦ within_variation o hη W n s (t s) hs hc w.1
  · exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hcount

end LastIterate.Refined

