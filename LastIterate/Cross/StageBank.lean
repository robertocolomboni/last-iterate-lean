module

public import LastIterate.Cross.PriorRun

/-! Simultaneous support of every lag in the finite product bank, and
actual observability of every older row in the stage learner's history.
No lag-validity assumption or extra independent random source. -/

public section
namespace LastIterate.Cross
open Set MeasureTheory ProbabilityTheory

theorem lagLaw_support (b : ℕ) : ∀ᵐ k ∂lagLaw b, b≤k ∧ k<2*b := by
  apply ae_iff.mpr
  apply (uniformOn_eq_zero_iff (Finset.finite_toSet _)).mpr
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro k ⟨hk,hn⟩
  exact hn (Finset.mem_Ico.mp hk)

theorem rowLaw_support {Q t : ℕ} (r : ℕ) (hQ : 0<Q) (ht : 0<t) :
    ∀ᵐ K ∂rowLaw Q r t, ∀ b : Fin r,t*Q^b.val≤K b ∧ K b<2*(t*Q^b.val) := by
  let ν := fun b : Fin r ↦ lagLaw (t*Q^b.val)
  let (b : Fin r) : IsProbabilityMeasure (ν b) := lagLaw_probability (Nat.mul_pos ht (pow_pos hQ _))
  apply ae_all_iff.mpr
  intro b
  exact (measurePreserving_eval ν b).quasiMeasurePreserving.ae (lagLaw_support _)

theorem bank_support {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Q m n r : ℕ} (hQ : 0<Q) :
    ∀ᵐ w ∂P.prod (bankLaw Q m n r), ∀ (i : BankIndex m n) (b : Fin r),
      (i.2.val+1)*Q^b.val≤bankRow (B := Fin r → ℕ) i w b ∧
      bankRow (B := Fin r → ℕ) i w b<2*((i.2.val+1)*Q^b.val) := by
  let ν := fun i : BankIndex m n ↦ rowLaw Q r (i.2.val+1)
  let (i : BankIndex m n) : IsProbabilityMeasure (ν i) := rowLaw_probability _ hQ (by omega)
  apply ae_all_iff.mpr
  intro i
  exact ((measurePreserving_eval ν i).comp (measurePreserving_snd (μ := P))).quasiMeasurePreserving.ae
    (rowLaw_support r hQ (by omega))

variable {Ω ι B Z E : Type*} [mΩ : MeasurableSpace Ω] [mB : MeasurableSpace B] [Fintype ι]
    [mZ : MeasurableSpace Z] [NormedAddCommGroup E] [MeasurableSpace E] {H : Set E}
    {μ : Measure Z} {loss : E → Z → ℝ} {η G : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {samples : ℕ → Ω → Z} {x₀ : H}
    (ν : ι → Measure B) [∀ i,IsProbabilityMeasure (ν i)]

omit [Fintype ι] mΩ in
theorem priorBank_reads (stage : ι → ℕ) {i : ι} {j : ℕ} (hi : stage i<j) :
    Measurable[priorBank (Ω := Ω) (B := B) stage j] (bankRow i) :=
  measurable_iff_comap_le.mpr (le_iSup_of_le i (le_iSup_of_le hi le_rfl))

theorem pastRun_reads (run : FiniteSampleRun P μ H loss η G n x₀ seed W samples)
    (stage : ι → ℕ) {i : ι} {j : ℕ} (hi : stage i<j) (s : ℕ) :
    Measurable[(pastRun ν run stage j).filtration s] (bankRow i) :=
  (priorBank_reads (Ω := Ω) (B := B) stage hi).mono
    (le_sup_right.trans (le_sup_left : (priorSeed seed stage j).field≤(pastRun ν run stage j).filtration s)) le_rfl

end LastIterate.Cross

