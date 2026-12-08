module

public import LastIterate.Cross.SuccessfulGeometry

/-! On a single putative high terminal path the actual active stages
supply every hypothesis of the cone contradiction. No independent
geometric certificates, near-minimizers or successful-path stopping
assumptions are supplied: the latter are derived by the no-overlap induction. -/

public section
namespace LastIterate.Cross
open Set Real MeasureTheory Signs Panel Panel.Commit
open scoped RealInnerProductSpace

variable {Ω Z : Type*} [MeasurableSpace Z] {d n r Q : ℕ}
    {H : Set (RowVector d)} {μ : Measure Z} [IsProbabilityMeasure μ] {loss : RowVector d → Z → ℝ}
    {η : ℝ} {W : ℕ → Ω → H} {x₀ : H}

theorem successful_path (p : PopulationLossOn H μ loss 1) (o : ProxObjective H (populationRisk μ loss))
    (hη : 0<η) (hH : Convex ℝ H) (g : (j : ℕ) → Data (RowVector d) (r+1) j → RowVector d)
    (hg : ∀ j a,Certifies H (populationRisk μ loss) a (g j a))
    {L h z C γ v u : ℝ} (hd : 0<d) (hQ : 0<Q) (hL : 1≤L) (hk : cutoff n Q (r+1) L<n)
    (hh : 0<h) (hv : 0≤v) (hγ : γ≤1)
    (hsize : 8*(4*(exp 1*4380000)*sqrt u)^2≤h)
    (hangle : 2/L+16*(4*(exp 1*4380000)*sqrt u)^2/h≤1/(4*sqrt d))
    (hB : 1≤4*(exp 1*4380000)*sqrt u)
    (hsep : 2+h/8≤L/2) (hvar : 2+v+h/8≤h/2)
    (hcap : C*(v+u)/γ≤h/8) (hprior : 2+h/8+v+C*u≤h)
    (hheight : (6*d:ℕ)*h≤L) (w : Ω × Bank (6*d) n (r+1)) :
    let m := 6*d
    let c := n-cutoff n Q (r+1) L
    let W' (a:ℕ) := W a ∘ (Prod.fst : Ω × Bank m n (r+1) → Ω)
    let V := forecastValue o hη W' n
    let lev (i : Fin m) := 2*L+(i.val+1)*h
    let τ := stageTime o hη W' n c L h
    (∀ i : Fin m,τ i.val w≤c ∧ w∈stageOK o hη W' n c z i.val (τ i.val w)) →
    (∀ i,V 0 w<lev i) → (∀ s<c, |V (s+1) w-V s w|≤2) →
    (∀ (i : BankIndex m n) (b : Fin (r+1)),(i.2.val+1)*Q^b.val≤bankRow (B := Fin (r+1) → ℕ) i w b) →
    (∀ (i : Fin m) (s : Fin (c+1)),w∈stageActive o hη W' n Q (r+1) c L h z i s.val →
      stageOutcome o hη W x₀ g hg hH m n Q c L h C γ u v i.val s.val w) →
    4*L<V n w → False := by
  intro m c W' V lev τ hhit hinit hjump hbank hgood hterminal
  let a := fun i : Fin m ↦ τ i.val w
  let t := fun i : Fin m ↦ stageT n Q (r+1) L (a i)
  let J := fun i : Fin m ↦ stageJ n L (a i)
  let cen := stageCenter o hη W m n (r+1) L
  let row := fun j s ↦ stageRecord o hη x₀ W m n Q (r+1) j s L h
  let R := fun i : Fin m ↦ row i.val (a i) w
  let q := fun i : Fin m ↦ cen i.val (a i) w
  let rep := fun j ↦ protocolRep g τ cen row j w
  let K := fun i : Fin m ↦ stageK m n (r+1) i.val (t i) w
  let ulist := fun (i : Fin m) (k : Fin i.val) ↦ (⟨stagePrefix g o hη x₀ W m n Q c L h i.val (a i) w k,
    stagePrefix_mem o hη x₀ W hH g hg m n Q c L h i.val (a i) w k⟩ : H)
  have gap (i j : Fin m) (hij : i<j) : lev i+h≤lev j := by
    have hi : (i.val:ℝ)+1≤j.val := by exact_mod_cast hij
    dsimp [lev]
    linarith only [mul_le_mul_of_nonneg_right hi hh.le]
  have day i := stage_dates hQ hL hk (hhit i).1
  have hallector : ∀ i : Fin m,w∈stageActive o hη W' n Q (r+1) c L h z i (a i) := by
    apply all_active_of_variation V lev _ _ w v hv (fun k j hkj ↦ ?_) hinit hjump hhit
    · intro i hi
      exact (hgood i ⟨a i,by have := (hhit i).1;dsimp [a];omega⟩ hi).1
    · linarith only [gap k j hkj,hvar,hh]
  have success i := hgood i ⟨a i,by have := (hhit i).1;dsimp [a];omega⟩ (hallector i)
  have visit (i : Fin m) : V (a i) w∈Icc (lev i) (lev i+2) := firstCross_visit (hinit i) hjump (hhit i).1
  have hpfx (i : Fin m) (k : Fin i.val) : (ulist i k : RowVector d)=rep k.val := by
    have he := panelPrefix_on_cell g τ (stageAnchor n L) (stageClose n Q (r+1) L)
      (fun s hs ↦ (stage_dates hQ hL hk hs).2.2.2.1)
      (fun s hs ↦ (stage_dates hQ hL hk hs).2.2.2.2.1) cen row x₀
      (fun (j : Fin m) ↦ stageOK o hη W' n c z j.val) i (hhit i).1 (hallector i)
    exact congrFun he k
  have hlev (i : Fin m) : lev i≤3*L := by
    have hi : (i.val:ℝ)+1≤(6*d:ℕ) := by exact_mod_cast i.2
    dsimp only [lev]
    linarith only [hheight,mul_le_mul_of_nonneg_right hi hh.le]
  have hFterminal : optimalRisk H μ loss+η*(4*L)<populationRisk μ loss (W' n w) := by
    change 4*L<excessRisk H μ loss (o.orbit η hη (W' n w) (n-n))/η at hterminal
    rw [Nat.sub_self,o.orbit_zero,lt_div_iff₀ hη] at hterminal
    unfold excessRisk at hterminal
    linarith only [hterminal]
  apply impossible_local_panels hd (p.convexOn hH) (by simpa using p.lipschitzOnWith (by norm_num))
    hη (by linarith : 0<L) hh hB hsize hangle hsep hvar hcap hγ hprior (W' n w) hFterminal
    lev (fun i ↦ V (a i) w) hlev gap visit R rep q J _ _ _ K (fun i b ↦ W' (n-K i b) w) ulist hpfx
    (fun i ↦ (success i).2.2.2)
  · intro i hne
    apply real_row_range o hη x₀ W m n Q (r+1) i.val (a i) L h w _ hne
    intro b
    have ho := day i
    have ht : 0<t i := ho.1
    have htn : t i≤n := ho.2.2.2.2.2.2.1
    let idx : BankIndex m n := (i,⟨t i-1,by omega⟩)
    have he := congrFun (congrFun (stageK_actual (Ω := Ω) (r := r+1) i ht htn) w) b
    change t i≤K i b
    rw [show K i b=bankRow (B := Fin (r+1) → ℕ) idx w b from he]
    apply le_trans _ (hbank idx b)
    change t i≤(t i-1+1)*Q^b.val
    rw [Nat.sub_add_cancel ht]
    exact Nat.le_mul_of_pos_right _ (pow_pos hQ _)
  · intro i
    have ho := day i
    have hhJ : J i≤n := by have := ho.2.2.1;change 2*J i≤n-a i at this;omega
    have hqv := (success i).1 (stageAnchor n L (a i)) ho.2.2.2.1 ho.2.2.2.2.1
    have hqf : populationRisk μ loss (q i)=optimalRisk H μ loss+η*V (stageAnchor n L (a i)) w :=
      forecast_identity o hη W' hhJ w
    refine ⟨(o.feasibleOrbit hη (J i) (W' (stageAnchor n L (a i)) w)).2,
      ho.1.trans_le ho.2.1,(le_div_iff₀ hη).mpr ?_,(success i).2.1,(success i).2.2.1⟩
    rw [hqf]
    have hv₀ : lev i-v≤V (stageAnchor n L (a i)) w := by linarith only [(abs_le.mp hqv).1,(visit i).1]
    linarith only [mul_le_mul_of_nonneg_right hv₀ hη.le]
  · intro i
    have he := repSeq.eq_1 g (fun j ω ↦ cen (j+1) (τ (j+1) ω) ω) (fun j ω ↦ row j (τ j ω) ω) i.val w
    change rep i.val=_ at he
    rw [he]
    exact (hg i.val (cen (i.val+1) (τ (i.val+1) w) w,R i,fun k : Fin i.val ↦ rep k.val)).1
  · intro i hi
    have he := repSeq.eq_1 g (fun j ω ↦ cen (j+1) (τ (j+1) ω) ω) (fun j ω ↦ row j (τ j ω) ω) i.val w
    change rep i.val=_ at he
    rw [he]
    exact hg _ _

end LastIterate.Cross

