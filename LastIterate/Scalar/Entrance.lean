module
public import LastIterate.Scalar.PathNoise
public import LastIterate.Scalar.FirstEntry
public import LastIterate.Scalar.UpperMean
public import LastIterate.StoppedHoeffding

/-! The upper chain from b enters the largest permissible low-risk level.
No all-comparator descent inequality for the comparison chain is assumed:
only its proved floor-p drift is needed. -/
@[expose] public section
namespace LastIterate.Scalar
open Set MeasureTheory Real
variable {a b η G : ℝ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : ℝ → Z → ℝ} {L : Z → ℝ}
namespace MomentLoss
variable (l : MomentLoss a b μ loss L)
include l

omit [IsProbabilityMeasure μ] in
theorem uniform (hb : ∀ z,L z≤G) : PopulationLossOn (Icc a b) μ loss G := by
  refine ⟨l.joint,l.convex,?_,l.anchor⟩
  intro x hx y hy z
  have h := (l.lip z).dist_le_mul _ hx _ hy
  rw [Real.coe_toNNReal _ (l.nonneg z),Real.dist_eq,dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hb z) (norm_nonneg _))

theorem largest_floor (p : Ivl a b) {A : ℝ} (hA : 0≤A) :
    ∃ u : Ivl a b, p≤u ∧ populationRisk μ loss u-populationRisk μ loss p≤A ∧
      ∀ x : Ivl a b,p≤x → u<x → A<populationRisk μ loss x-populationRisk μ loss p := by
  let F (x : Ivl a b) := populationRisk μ loss x-populationRisk μ loss p
  let U := {x : Ivl a b | p≤x ∧ F x≤A}
  have hc : IsClosed U := isClosed_Ici.inter (isClosed_le (l.risk_lipschitz.continuous.sub continuous_const) continuous_const)
  have hp : p∈U := ⟨le_rfl,by simpa [F] using hA⟩
  obtain ⟨u,hu,hmax⟩ := hc.isCompact.exists_isMaxOn ⟨p,hp⟩ continuous_subtype_val.continuousOn
  refine ⟨u,hu.1,hu.2,fun x hx hux ↦ lt_of_not_ge fun h ↦ ?_⟩
  exact hux.not_ge (isMaxOn_iff.mp hmax x ⟨hx,h⟩)

noncomputable def scalarNoise (p x : Ivl a b) (z : Z) := populationRisk μ loss x-populationRisk μ loss p-(loss x z-loss p z)

theorem noise_meas (p : Ivl a b) : Measurable (fun q : Ivl a b × Z ↦ scalarNoise (μ:=μ) (loss:=loss) p q.1 q.2) :=
  ((l.risk_lipschitz.continuous.measurable.comp measurable_fst).sub measurable_const).sub
    (l.joint.sub (l.joint.comp (measurable_const.prodMk measurable_snd)))

theorem noise_hoeffding {p : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    (hb : ∀ z,L z≤G) (hG : 0<G) (hwidth : 0<b-a) {n : ℕ} (hn : 0<n)
    (x : Ivl a b) {r : ℝ} (hr : 0≤r) :
    (Chain.law μ n).real {z | r≤Chain.total (l.map η p) (scalarNoise (μ:=μ) (loss:=loss) p) n x z} ≤
      exp (-r^2/(2*n*((b-a)*G)^2)) := by
  let f := scalarNoise (μ:=μ) (loss:=loss) p
  let s := (b-a)*G
  have hs : 0<s := mul_pos hwidth hG
  have hd (x : Ivl a b) : G*‖(x:ℝ)-p‖≤s := by
    rw [Real.norm_eq_abs,mul_comm]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [p.2.2,x.2.1],by linarith [p.2.1,x.2.2]⟩) hG.le
  have hpop := l.uniform hb
  have hf (w : Ivl a b) (z : Z) : |f w z| ≤ 2*s := by
    exact (abs_sub _ _).trans (by
      have hc := (hpop.abs_risk_sub_le w.2 p.2).trans (hd w)
      have hl := (hpop.sample_lipschitz _ w.2 _ p.2 z).trans (hd w)
      linarith only [hc,hl])
  apply Chain.total_hoeffding μ (l.map_measurable η p) (l.noise_meas p) hf hs _ hn x hr
  intro w t _
  have h := hpop.sample_noise_mgf p w hp hs.le (hd w) t
  simpa only [excessRisk,optimalRisk_eq_of_min p.2 hp,scalarNoise] using h

omit [IsProbabilityMeasure μ] in
theorem missed_path {p u : Ivl a b} (hη : 0<η) (hG : 0≤G) (hb : ∀ z,L z≤G) {A : ℝ}
    (hfloor : ∀ x : Ivl a b,p≤x → u<x → A<populationRisk μ loss x-populationRisk μ loss p)
    (n : ℕ) (x : Ivl a b) (hx : p≤x) (z : Fin n → Z) (h : Chain.avoids (l.map η p) (Iic u) n x z) :
    2*η*(n*A-Chain.total (l.map η p) (scalarNoise (μ:=μ) (loss:=loss) p) n x z) ≤
      energy p x+5*n*(η*G)^2 := by
  induction n generalizing x with
  | zero => simpa [Chain.total,energy] using sq_nonneg ((x:ℝ)-p)
  | succ n ih =>
    have h₁ := hfloor x hx (lt_of_not_ge h.1)
    have h₂ := l.map_descent hη p x (z 0)
    have h₃ := ih (l.map η p x (z 0)) (l.floor_le ..) (fun i ↦ z i.succ) h.2
    have hsq := sq_le_sq' (show -(η*G)≤η*L (z 0) from (neg_nonpos.mpr (mul_nonneg hη.le hG)).trans (mul_nonneg hη.le (l.nonneg _)))
      (mul_le_mul_of_nonneg_left (hb _) hη.le)
    dsimp only [Chain.total,scalarNoise,energy] at h₃ ⊢
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left h₁.le (show 0≤2*η by positivity),h₂,h₃,hsq]

theorem entry_tail {p : Ivl a b} (hp : IsMinOn (populationRisk μ loss) (Icc a b) p)
    (hη : 0<η) (hG : 0<G) (hb : ∀ z,L z≤G) (hwidth : 0<b-a) {n : ℕ} (hn : 0<n)
    (top : Ivl a b) (htop : ∀ x,x≤top) {r : ℝ} (hr : 0≤r) :
    ∃ u : Ivl a b, p≤u ∧ populationRisk μ loss u-populationRisk μ loss p ≤
      (b-a)^2/(2*n*η)+(5/2)*η*G^2+r/n ∧
      Chain.miss μ (l.map η p) (Iic u) n top ≤ exp (-r^2/(2*n*((b-a)*G)^2)) := by
  let A := (b-a)^2/(2*n*η)+(5/2)*η*G^2+r/n
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  obtain ⟨u,hpu,hA,hfloor⟩ := l.largest_floor p (A:=A) (by dsimp [A]; positivity)
  refine ⟨u,hpu,hA,le_trans (measureReal_mono ?_) (l.noise_hoeffding (η:=η) hp hb hG hwidth hn top hr)⟩
  intro z hz
  have h := l.missed_path hη hG.le hb hfloor n top (htop p) z hz
  have he : energy p top≤(b-a)^2 := by
    apply sq_le_sq'; all_goals linarith [top.2.1,top.2.2,p.2.1,p.2.2]
  have hid : 2*η*n*A=(b-a)^2+5*n*(η*G)^2+2*η*r := by dsimp [A]; field_simp [hη.ne',hN.ne']
  change r ≤ _
  apply (mul_le_mul_iff_right₀ (show 0<2*η by positivity)).mp
  nlinarith only [h,hid,he]

end MomentLoss
end LastIterate.Scalar
