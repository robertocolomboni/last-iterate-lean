module
public import LastIterate.OraclePanel.FixedSpec
/-! Mixture of actual selected lag fluctuations, without an error factor
for all possible lengths. The input coupled inequalities may hold a.e. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped RealInnerProductSpace BigOperators
variable {Ω T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k r n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ}
    {η : ℝ} {w : Fin k → Ω → H} {g : Ω → RowVector d} {b : Ω → ℝ} {X : ℕ → Ω → Packet d k}
    {U : Ω → T} {κ : Kernel T (Packet d k)} [IsMarkovKernel κ]

theorem chosen_noise (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (hW : ∀ t≤n,Measurable[ℱ t] (W t))
    (o : ProxObjective H F) (hη : 0<η) (hD : ∀ x y:H,‖(x:RowVector d)-y‖≤2)
    {s J : ℕ} (hs : s+J≤n) {K u : ℝ} (hK : 0<K) (hu : 2≤u)
    (I : Set Ω) (hI : MeasurableSet[ℱ s] I) (hm : MotionBudget P ℱ W o I s n J η K u)
    (Cpl : Coupling P ℱ W o hη n J I w g b X U κ)
    (L : Fin r → Finset ℕ) (hl : ∀ i,∀ j∈L i,0<j ∧ j≤J)
    (a : Ω → Fin r → ℕ) (ha : Measurable a) (hind : Indep (ℱ n) (MeasurableSpace.comap a inferInstance) P)
    (hav : ∀ᵐ ω ∂P,∀ i,a ω i∈L i) :
    ∃ B : Set Ω,MeasurableSet[ℱ n ⊔ MeasurableSpace.comap a inferInstance] B ∧
      CondSmall P (ℱ s) B (r*(3*exp (-u))) ∧ ∀ᵐ ω ∂P,ω∈I → ω∉B → ∀ i,
        ‖(W n ω:RowVector d)-W (n-a ω i) ω‖≤K*η*sqrt (a ω i*u) ∧
        -(20*K*η*a ω i*u)≤∑ l∈Finset.range (a ω i),⟪(X (n-a ω i+l) ω).1-g ω,(W (n-a ω i+l) ω:RowVector d)-W n ω⟫ := by
  classical
  let Good (j : ℕ) (ω : Ω) := ω∈I → ‖(W n ω:RowVector d)-W (n-j) ω‖≤K*η*sqrt (j*u) ∧
    -(20*K*η*j*u)≤∑ l∈Finset.range j,⟪(X (n-j+l) ω).1-g ω,(W (n-j+l) ω:RowVector d)-W n ω⟫
  let V := {j : ℕ // 0<j ∧ j≤J}
  have hall (j : V) : ∃ E : Set Ω,MeasurableSet[ℱ n] E ∧ CondSmall P (ℱ s) E (3*exp (-u)) ∧
      ∀ᵐ ω ∂P,ω∉E → Good j.val ω := by
    obtain ⟨hj,hv⟩ := j.property
    have he : n-j.val+j.val=n := by omega
    have hh (i) (hi:i<j.val) : ∃ t,t<J ∧ n-J+t=n-j.val+i := ⟨J-j.val+i,by omega,by omega⟩
    have hmX i (hi:i<j.val) : Measurable[ℱ (n-j.val+i+1)] (X (n-j.val+i)) := by
      obtain ⟨t,ht,he⟩ := hh i hi;rw [←he];exact Cpl.adapted _ ht
    have hfX i (hi:i<j.val) : newLaw P ℱ X (n-j.val+i)=ᵐ[P] fun ω ↦ κ (U ω) := by
      obtain ⟨t,ht,he⟩ := hh i hi;rw [←he];exact Cpl.fresh _ ht
    have hbX i (hi:i<j.val) : ∀ᵐ ω ∂P,‖(X (n-j.val+i) ω).1‖≤1 := by
      obtain ⟨t,ht,he⟩ := hh i hi;rw [←he];exact Cpl.slope_cap _ ht
    obtain ⟨E,hmE,hc,hg⟩ := signed_window ℱ W hW o hη hD (by omega : s≤n-j.val) hj he.le hK hu I hI
      (hm j.val hj hv) X U κ (Cpl.parameter.mono (ℱ.mono (by omega)) le_rfl) hmX hfX g
      (Cpl.grad.mono (ℱ.mono (by omega)) le_rfl) _ Cpl.means hbX
    refine ⟨E,hmE,hc,?_⟩
    filter_upwards [hg] with ω hω
    intro he' hi
    simpa only [he] using hω hi he'
  choose E hE hc hg using hall
  let D (j : ℕ) := if hj : 0<j ∧ j≤J then E ⟨j,hj⟩ else ∅
  obtain ⟨B,hmB,hcB,hB⟩ := choose_lag_exceptions (ℱ.mono (by omega : s≤n)) (ℱ.le n) L ha hind
    (fun j ω ↦ ω∉D j) (by positivity : 0≤3*exp (-u)) (fun i j hji ↦ by
      have hv := hl i j hji
      exact ⟨E ⟨j,hv⟩,hE _,hc _,fun ω hh ↦ by simpa only [D,dite_eq_left hv] using hh⟩)
  refine ⟨B,hmB,hcB,?_⟩
  filter_upwards [ae_all_iff.mpr hg,hav] with ω he hh
  intro hi hout i
  have hl' := hl i _ (hh i)
  exact he ⟨a ω i,hl'⟩ (by simpa only [D,dite_eq_left hl'] using hB ω hout i (hh i)) hi
end LastIterate.OraclePanel
