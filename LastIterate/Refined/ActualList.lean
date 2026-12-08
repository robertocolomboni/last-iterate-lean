module
public import LastIterate.Refined.Acceptance

/-! Apply the measurable accepted-list construction to the independent lag
bank. Earlier candidate rows, and their accept/reject flags, may be read at
their own closing dates; the current row is not in the prior seed. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Panel.Commit Cross
variable {Ω Z E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set E} {loss : E → Z → ℝ} {η : ℝ} {n m Q r : ℕ} {seed : InitialInformation Ω}
    {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}

noncomputable def protoRow (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (x₀ : H) (W : ℕ → Ω → H) (m n Q r : ℕ) (L h : ℝ) (i : Fin m) (s : ℕ)
    (w : Ω × Bank m n r) (b : Fin r) : E :=
  (filteredRow o hη x₀ (fun a ↦ W a ∘ Prod.fst) n s (stopT n Q r L s)
    (stageK m n r i.val (stopT n Q r L s)) h w b : H)

noncomputable def protoCenter (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (m n r : ℕ) (L : ℝ) (_ : Fin m) (s : ℕ) (w : Ω × Bank m n r) : E :=
  o.feasibleOrbit hη (stopJ n L s) (W (n-stopJ n L s) w.1)

noncomputable def protoPrefix (g : (j : ℕ) → Data E (r+1) j → E) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (x₀ : H) (W : ℕ → Ω → H) (n Q c : ℕ) (L h z v : ℝ) (i : Fin m) (s : ℕ) :
    Ω × Bank m n (r+1) → Fin m → E :=
  let W' := fun a ↦ W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
  let τ := fun i : Fin m ↦ stageTime o hη W' n c L h i.val
  let K := fun j : Fin m ↦ stageK (Ω := Ω) m n (r+1) j.val
  let cen := protoCenter o hη W m n (r+1) L
  panelList g τ c (fun u ↦ n-stopT n Q (r+1) L u) (acceptCell o hη W' n Q (r+1) c L h z v K)
    cen (protoRow o hη x₀ W m n Q (r+1) L h) x₀ i (n-stopJ n L s) (cen i s)

omit mΩ [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem protoPrefix_mem (g : (j : ℕ) → Data E (r+1) j → E) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (x₀ : H) (W : ℕ → Ω → H) (hH : Convex ℝ H) (hg : ∀ j p,Certifies H (populationRisk μ loss) p (g j p))
    (n Q c : ℕ) (L h z v : ℝ) (i : Fin m) (s : ℕ) (w : Ω × Bank m n (r+1)) (b : Fin m) :
    protoPrefix g o hη x₀ W n Q c L h z v i s w b ∈ H := by
  have hrow (τ : Fin m → _ → ℕ) (close) (d₀) (k) (j : Fin (r+1)) :
      oldAt τ c close (protoRow o hη x₀ W m n Q (r+1) L h) (fun _ ↦ (x₀:E)) i d₀ k w j∈H := by
    unfold oldAt
    split_ifs
    · unfold readBy
      split_ifs
      · exact (filteredRow o hη x₀ _ _ _ _ _ _ w j).2
      · exact x₀.2
    · exact x₀.2
  unfold protoPrefix panelList padded
  split_ifs
  all_goals try exact x₀.2
  all_goals
    unfold compressedRep
    rw [repSeq]
    apply convexHull_min _ hH (hg _ _).1
    rintro y ⟨j,rfl⟩
    dsimp only
    split_ifs <;> first | exact hrow _ _ _ _ j | exact x₀.2

variable (ν : BankIndex m n → Measure (Fin (r+1) → ℕ)) [∀ j,IsProbabilityMeasure (ν j)]

theorem protoPrefix_adapted (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W samples)
    (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (g : (j : ℕ) → Data E (r+1) j → E) (hg : ∀ j,Measurable (g j)) (hQ : 0<Q) {L : ℝ} (hL : 1≤L)
    (hk : cutoff n Q (r+1) L<n) (h z v : ℝ) (i : Fin m) (s : ℕ) :
    Measurable[(pastRun ν run stageOf i.val).filtration (n-stopJ n L s)]
      (protoPrefix g o hη x₀ W n Q (n-cutoff n Q (r+1) L) L h z v i s) := by
  let R := pastRun ν run stageOf i.val
  let c := n-cutoff n Q (r+1) L
  let ℱ := R.filtration
  have hroom u (hu : u≤c) := stop_room hQ hL hk hu
  have ha u (hu : u≤c) : u≤n-stopT n Q (r+1) L u := (hroom u hu).2.2.2.2.1
  have hcen u (j : Fin m) : Measurable[ℱ (n-stopJ n L u)] (protoCenter o hη W m n (r+1) L j u) :=
    measurable_subtype_coe.comp ((o.feasibleOrbit_measurable hη _).comp (R.adapted _ (Nat.sub_le ..)))
  apply panelList_measurable ℱ g hg _ (fun k ↦ R.first_forecast_crossing_stopping p o hη (Nat.sub_le ..) _) _ ha
  · intro j hji u hu
    exact accept_adapted R p o hη (Nat.sub_le ..) _ _ _ _ _ _ _ (ha u hu) (stageK_past ν run hji _ _)
  · intro j _ u hu
    exact (hcen u j).mono (ℱ.mono (Nat.sub_le_sub_left (hroom u hu).2.1 n)) le_rfl
  · intro j hji u hu
    let t := stopT n Q (r+1) L u
    have hK : Measurable[ℱ (n-t)] (stageK (Ω := Ω) m n (r+1) j.val t) :=
      stageK_past ν run (j := j.val) (i := i.val) hji _ _
    have hr := filteredRow_measurable R p o hη (t := t) (ha u hu) _ hK h
    let _ := ℱ (n-stopT n Q (r+1) L u)
    exact measurable_pi_iff.mpr (fun b ↦ measurable_subtype_coe.comp ((measurable_pi_apply b).comp hr))
  · exact hcen s i

end LastIterate.Refined
