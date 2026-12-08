module
public import LastIterate.OraclePanel.Score
/-! Telescope the oracle's comparisons, not sample-loss comparisons:
the post-selected chord enters only the linear score, leaving exactly
the fluctuation of the centered slope paired with W_i-x. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set Filter MeasureTheory ProbabilityTheory Real Panel Signs
open scoped RealInnerProductSpace BigOperators
variable {d k : ℕ}

theorem weighted_packet (a : Packet d k) (w : Fin k → RowVector d) (x y g : RowVector d)
    (β : Fin k → ℝ) (hβ : ∑ i,β i=1) (F : RowVector d → ℝ) (b : ℝ) :
    let p := x-∑ i,β i • w i
    let m i := F (w i)-(b+⟪w i,g⟫)
    ∑ i,β i*(⟪a.1,y-w i⟫-a.2 i)=
      (b+⟪y,g⟫-∑ i,β i*F (w i))+⟪panelPack p β,centered g m a⟫+⟪a.1-g,y-x⟫ := by
  intro p m
  have hM := plane_identity g b F w x β hβ
  change ⟪p,g⟫-∑ i,β i*m i=(b+⟪x,g⟫)-_ at hM
  rw [score_identity,hM,show ⟪p,a.1⟫=⟪a.1,x⟫-∑ i,β i*⟪a.1,w i⟫ by
    dsimp [p];rw [real_inner_comm,inner_sub_right,inner_sum];simp_rw [real_inner_smul_right]]
  simp only [inner_sub_right,inner_sub_left,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,hβ,one_mul]
  rw [real_inner_comm g y,real_inner_comm g x];ring

theorem sum_packet_steps (η : ℝ) (W : ℕ → RowVector d) (X : ℕ → Packet d k)
    (w : Fin k → RowVector d) (β : Fin k → ℝ) (hb : ∀ i,0≤β i) (hβ : ∑ i,β i=1) {s j : ℕ}
    (hstep : ∀ l<j,∀ i,2*η*(⟪(X (s+l)).1,W (s+l)-w i⟫-(X (s+l)).2 i) ≤
      ‖W (s+l)-w i‖^2-‖W (s+l+1)-w i‖^2+η^2) :
    2*η*(∑ l∈Finset.range j,∑ i,β i*(⟪(X (s+l)).1,W (s+l)-w i⟫-(X (s+l)).2 i)) ≤
      ‖W (s+j)-W s‖^2-2*⟪W (s+j)-∑ i,β i • w i,W (s+j)-W s⟫+j*η^2 := by
  let G l i := ⟪(X (s+l)).1,W (s+l)-w i⟫-(X (s+l)).2 i
  have h (i) : 2*η*(∑ l∈Finset.range j,G l i)≤ ‖W s-w i‖^2-‖W (s+j)-w i‖^2+j*η^2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hh := ih (fun t ht ↦ hstep t (by omega))
      have hlast := hstep j (by omega) i
      change 2*η*G j i≤_ at hlast
      rw [Finset.sum_range_succ,show s+(j+1)=s+j+1 by omega]
      push_cast;linarith only [hh,hlast]
  have ha := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ mul_le_mul_of_nonneg_left (h i) (hb i))
  change 2*η*(∑ l∈Finset.range j,∑ i,β i*G l i)≤_
  rw [Finset.sum_comm]
  have eq : (∑ i,β i*(2*η*(∑ l∈Finset.range j,G l i)))=2*η*(∑ i,∑ l∈Finset.range j,β i*G l i) := by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;rw [←Finset.mul_sum];ring
  rw [←eq]
  refine ha.trans_eq ?_
  simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hβ,one_mul,weighted_chord_identity (W (s+j)) (W s) w β hβ]

theorem packet_chord (η : ℝ) (hη : 0≤η) (W : ℕ → RowVector d) (X : ℕ → Packet d k)
    (w : Fin k → RowVector d) (β : Fin k → ℝ) (hb : ∀ i,0≤β i) (hβ : ∑ i,β i=1)
    (F : RowVector d → ℝ) (b : ℝ) (g : RowVector d) {s j : ℕ} (floor noise : ℝ)
    (hstep : ∀ l<j,∀ i,2*η*(⟪(X (s+l)).1,W (s+l)-w i⟫-(X (s+l)).2 i) ≤
      ‖W (s+l)-w i‖^2-‖W (s+l+1)-w i‖^2+η^2)
    (hfloor : ∀ l<j,floor≤b+⟪W (s+l),g⟫)
    (hnoise : -noise≤∑ l∈Finset.range j,⟪(X (s+l)).1-g,W (s+l)-W (s+j)⟫)
    (hwin : -‖W (s+j)-∑ i,β i • w i‖≤∑ l∈Finset.range j,
      ⟪panelPack (W (s+j)-∑ i,β i • w i) β,centered g (fun i ↦ F (w i)-(b+⟪w i,g⟫)) (X (s+l))⟫) :
    let x := W (s+j)
    let p := x-∑ i,β i • w i
    ⟪p,x-W s⟫≤η*‖p‖+η*j*(∑ i,β i*F (w i)-floor)+η*noise+(‖x-W s‖^2+j*η^2)/2 := by
  intro x p
  let z := ∑ i,β i*F (w i)
  let e l := ⟪(X (s+l)).1-g,W (s+l)-x⟫
  let v l := ⟪panelPack p β,centered g (fun i ↦ F (w i)-(b+⟪w i,g⟫)) (X (s+l))⟫
  let gap l := ∑ i,β i*(⟪(X (s+l)).1,W (s+l)-w i⟫-(X (s+l)).2 i)
  have hsum := Finset.sum_le_sum (s:=Finset.range j) (fun l hl ↦ show floor-z+v l+e l≤gap l by
    have h := weighted_packet (X (s+l)) w x (W (s+l)) g β hβ F b
    change gap l=(b+⟪W (s+l),g⟫-z)+v l+e l at h
    rw [h];linarith only [hfloor l (Finset.mem_range.mp hl)])
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  change -noise≤∑ l∈Finset.range j,e l at hnoise
  change -‖p‖≤∑ l∈Finset.range j,v l at hwin
  have h := sum_packet_steps η W X w β hb hβ hstep
  change 2*η*(∑ l∈Finset.range j,gap l)≤‖x-W s‖^2-2*⟪p,x-W s⟫+j*η^2 at h
  have hbase : (j:ℝ)*(floor-z)-noise-‖p‖≤∑ l∈Finset.range j,gap l := by linarith only [hsum,hnoise,hwin]
  change ⟪p,x-W s⟫≤η*‖p‖+η*j*(z-floor)+η*noise+(‖x-W s‖^2+j*η^2)/2
  nlinarith only [h,mul_le_mul_of_nonneg_left hbase (by positivity : 0≤2*η)]
end LastIterate.OraclePanel
