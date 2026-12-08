module
public import LastIterate.OraclePanel.CellPacket
public import LastIterate.OraclePanel.StoppedData
/-! The true joint law at the random anchor becomes the single fixed
history law on the cell. Replace past parameters only off that cell. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace ProbabilityTheory
variable {Ω T : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω}
    [IsProbabilityMeasure P] {d k n : ℕ} {H : Set (RowVector d)} {F : RowVector d → ℝ} {η : ℝ}
    {w : Fin k → Ω → H} {g : Ω → RowVector d} {b : Ω → ℝ} {X : ℕ → Ω → Packet d k}
    {U : Ω → T} {κ : Kernel T (Packet d k)} [IsMarkovKernel κ]

def atAnchor {S : Type*} (τ : Ω → ℕ) (t : ℕ) (f : Ω → S) (x : S) (ω:Ω) := if τ ω=t then f ω else x
omit mΩ in
theorem atAnchor_eq {S : Type*} {τ : Ω → ℕ} {t : ℕ} (f : Ω → S) (x : S) {ω : Ω} (h : τ ω=t) :
    atAnchor τ t f x ω=f ω := ite_eq_left h

omit [IsMarkovKernel κ] in
theorem joint_on_cell (ℱ : Filtration ℕ mΩ) (W : ℕ → Ω → H) (o : ProxObjective H F) (hη : 0<η)
    {J : Ω → ℕ} (hτ : IsStoppingTime ℱ (fun ω ↦ ((n-J ω:ℕ):WithTop ℕ)))
    (Cpl : ActualCoupling P ℱ W o hη n J hτ w g b X U κ)
    {s L : ℕ} (hs : s+L≤n) {I : Set Ω} (hI : MeasurableSet[ℱ s] I) (hp : P I≠0)
    (he : ∀ ω∈I,J ω=L) :
    let _ := cond_isProbabilityMeasure hp
    ∃ w' g' b' U', Coupling P[|I] ℱ W o hη n L univ w' g' b' X U' κ ∧
      ∀ ω∈I,∀ i,w' i ω=w i ω := by
  classical
  let : IsProbabilityMeasure P[|I] := cond_isProbabilityMeasure hp
  obtain ⟨ref⟩ := nonempty_of_isProbabilityMeasure P
  let τ (ω:Ω) := n-J ω
  let ww (i:Fin k) := atAnchor τ (n-L) (w i) (W 0 ref)
  let gg  := atAnchor τ (n-L) g 0
  let bb  := atAnchor τ (n-L) b 0
  let UU  := atAnchor τ (n-L) U (U ref)
  have hτI ω (hω:ω∈I) : τ ω=n-L := by simp [τ,he ω hω]
  have hI' := ℱ.le s _ hI
  refine ⟨ww,gg,bb,UU,?_,fun ω hi i ↦ atAnchor_eq _ _ (hτI _ hi)⟩
  refine ⟨fun i ↦ query_at_slice ℱ hτ _ _ (Cpl.old i) _,query_at_slice ℱ hτ _ _ Cpl.grad _,
    query_at_slice ℱ hτ _ _ Cpl.offset _,query_at_slice ℱ hτ _ _ Cpl.parameter _,
    fun i hi ↦ Cpl.adapted _ (by omega),?_,?_,?_,?_,?_⟩
  · intro i hi
    have hn : n-L+i<n := by omega
    have hh := cell_packet_law ℱ X (n-L+i) (ℱ.mono (by omega : s≤n-L+i) _ hI) hp
      ((Cpl.adapted _ hn).mono (ℱ.le _) le_rfl)
    refine hh.trans ((cell_ae hI').mpr ?_)
    filter_upwards [Cpl.fresh _ hn] with ω hw hiI
    change newLaw P ℱ X (n-L+i) ω=κ (atAnchor τ (n-L) U (U ref) ω)
    rw [atAnchor_eq _ _ (hτI ω hiI)]
    exact hw (by rw [he ω hiI];omega)
  · apply (cell_ae hI').mpr
    filter_upwards [Cpl.means] with ω hw hiI
    have hz : meanSlacks F ww gg bb ω=meanSlacks F w g b ω := by
      funext i;simp only [meanSlacks,ww,gg,bb,atAnchor_eq _ _ (hτI ω hiI)]
    simpa only [hz,gg,UU,atAnchor_eq _ _ (hτI ω hiI)] using hw
  · intro i hi
    apply (cell_ae hI').mpr
    filter_upwards [Cpl.slope_cap (n-L+i) (by omega)] with ω hw hiI
    exact hw (by rw [he ω hiI];omega)
  · apply (cell_ae hI').mpr
    filter_upwards [Cpl.plane] with ω hw hiI _ y hy
    have hp' := hw y hy
    simpa only [gg,bb,atAnchor_eq _ _ (hτI ω hiI),he ω hiI] using hp'
  · apply (cell_ae hI').mpr
    filter_upwards [Cpl.step] with ω hw hiI _ t ht hn i
    have hh := hw t (by rwa [he ω hiI]) hn i
    simpa only [ww,atAnchor_eq _ _ (hτI ω hiI)] using hh
end LastIterate.OraclePanel
