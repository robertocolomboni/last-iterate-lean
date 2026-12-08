module

public import LastIterate.Panel.LocalPath
public import LastIterate.Panel.LocalSuffix

/-! # Intersecting strict retained-count and simultaneous sign events -/
public section
namespace LastIterate.Panel
open Set MeasureTheory ProbabilityTheory Real LastIterate.Signs
open scoped BigOperators RealInnerProductSpace

variable {d k r n : ℕ} {Z A : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : Set (RowVector d)} {loss : RowVector d → Z → ℝ}

/-- Actual candidate counts and one simultaneous assertion for every
simplex coefficient vector. For the empty simplex only the first clause
has content; no special extra nonempty-list hypothesis is imposed. -/
@[expose] noncomputable def LocalConclusions (F : RowVector d → ℝ) (η γ C v u base : ℝ)
    (x : H) (K : Fin r → ℕ) (w : Fin k → H) (a : Fin r → H) : Prop := by
  classical
  let cap := base+η*(C*(v+u)/γ)
  exact (1-γ)*r < ((Finset.univ.filter fun i:Fin r ↦ F (a i) ≤ cap).card:ℝ) ∧
    ∀ β : Fin k → ℝ, (∀ i,0 ≤ β i) → ∑ i, β i = 1 →
      let barF := ∑ i, β i*F (w i)
      let p := (x:RowVector d) - ∑ i, β i • (w i:RowVector d)
      barF ≤ base-η*(v+C*u) → ∃ i,F (a i)≤cap ∧
        ⟪p,(x:RowVector d)-a i⟫ ≤ η*‖p‖+η*K i*(barF-base+η*(v+C*u))

/-- Numeric absorption and the exact count intersection at a single path.
No sign or score is required to have been tested only against fixed
terminal weights. -/
theorem finish_local_path (p : PopulationLossOn H μ loss 1) {W : ℕ → H} (z : ℕ → Z)
    {η γ C L K v u base : ℝ} (hη : 0<η) (hγ : 0<γ) (hv : 0≤v) (hu : 2≤u)
    (hL : 1≤L) (hC₁ : 32*L ≤ C) (hC₂ : L+20*K+K^2+1 ≤ C)
    (step : HasSteps H (fun i ↦ (W i:RowVector d)) (fun i y ↦ loss y (z i)) η 1 n)
    (a : Fin r → ℕ) (han : ∀ b,a b≤n) (U : A) (anchor : A → H) (w : Fin k → A → H)
    (h : A → Z → RowVector d) (hb : ∀ q y, ‖h q y‖≤1)
    (hsupp : ∀ q y, RelativeSupport H (fun v ↦ loss v y) (anchor q) (h q y))
    (hfloor : ∀ b,∀ l≤a b, base-η*(v+L*u) ≤ populationRisk μ loss (anchor U) +
      ⟪∫y,h U y ∂μ,(W (n-a b+l):RowVector d)-anchor U⟫)
    (hfinal : base-η*(v+L*u) ≤ populationRisk μ loss (anchor U) +
      ⟪∫y,h U y ∂μ,(W n:RowVector d)-anchor U⟫)
    (hd : ∀ b, ‖(W n:RowVector d)-W (n-a b)‖ ≤ K*η*sqrt (a b*u))
    (hnoise : ∀ b, -(20*K*η*a b*u) ≤ ∑ l∈Finset.range (a b),
      ⟪h U (z (n-a b+l))-∫y,h U y ∂μ,(W (n-a b+l):RowVector d)-W n⟫)
    (hcount : ((Finset.univ.filter fun b:Fin r ↦ base+32*(η*(v+L*u))/γ < populationRisk μ loss (W (n-a b))).card:ℝ) < γ*r)
    (hsign : ∀ θ, γ*r ≤ weakPassCount (fun b ↦ ∑ l∈Finset.range (a b), panelScore μ loss anchor w h U (z (n-a b+l)))
      θ (scoreCap μ (panelScore μ loss anchor w h U) θ)) :
    LocalConclusions (populationRisk μ loss) η γ C v u base (W n) a (fun i ↦ w i U) (fun b ↦ W (n-a b)) := by
  classical
  let cap := base+η*(C*(v+u)/γ)
  let bad := Finset.univ.filter fun b:Fin r ↦ cap < populationRisk μ loss (W (n-a b))
  let ok := Finset.univ.filter fun b:Fin r ↦ populationRisk μ loss (W (n-a b)) ≤ cap
  have hu₀ : 0≤u := by linarith
  have hC : L≤C := by linarith only [hL,hC₁]
  have hc : base+32*(η*(v+L*u))/γ ≤ cap := by
    change base+_ ≤ base+_
    apply add_le_add le_rfl
    rw [← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hγ).mpr
    have h₁ := mul_le_mul_of_nonneg_right (show (32:ℝ)≤C by linarith only [hL,hC₁]) hv
    have h₂ := mul_le_mul_of_nonneg_right hC₁ hu₀
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hη.le]
  have hbad : (bad.card:ℝ)<γ*r := (Nat.cast_le.mpr (Finset.card_le_card
    (fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc.trans_lt (Finset.mem_filter.mp (show b∈bad from hb)).2⟩))).trans_lt hcount
  have hsplit : (ok.card:ℝ)+(bad.card:ℝ)=r := by
    have he := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun b:Fin r ↦ populationRisk μ loss (W (n-a b))≤cap)
    exact_mod_cast (show ok.card+bad.card=r by simpa [ok,bad] using he)
  refine ⟨by change (1-γ)*r < (ok.card:ℝ); linarith only [hbad,hsplit],?_⟩
  intro β hβ hsβ barF chord hbar
  let θ := panelPack ((W n:RowVector d)-(anchor U:RowVector d)) β
  have hlow : barF ≤ populationRisk μ loss (anchor U) + ⟪∫y,h U y ∂μ,(W n:RowVector d)-anchor U⟫ :=
    (hbar.trans (by nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hu₀) hη.le])).trans hfinal
  have hcap := panelScore_cap_chord p anchor w h hb hsupp U (W n) β hβ hsβ hlow
  let S b := ∑ l∈Finset.range (a b), panelScore μ loss anchor w h U (z (n-a b+l))
  let good := Finset.univ.filter fun b ↦ -scoreCap μ (panelScore μ loss anchor w h U) θ ≤ ⟪θ,S b⟫
  have hsg : γ*r ≤ (good.card:ℝ) := by simpa only [weakPassCount_eq_card] using hsign θ
  have hx : ¬ good ⊆ bad := fun hsub ↦ not_lt_of_ge (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hbad.trans_le hsg)
  obtain ⟨b,hbg,hbb⟩ := Finset.not_subset.mp hx
  have hn : n-a b+a b=n := Nat.sub_add_cancel (han b)
  have hbw := (neg_le_neg hcap).trans (Finset.mem_filter.mp hbg).2
  change -‖chord‖ ≤ ⟪θ,∑ l∈Finset.range (a b),panelScore μ loss anchor w h U (z (n-a b+l))⟫ at hbw
  rw [inner_sum] at hbw
  refine ⟨b,le_of_not_gt (fun he ↦ hbb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)),?_⟩
  have hch := successful_lag_chord (W:=W) (μ:=μ) z hη.le step anchor w h U (hsupp U) β hβ hsβ
    (s:=n-a b) (j:=a b) hn.le (base-η*(v+L*u)) (20*K*η*a b*u)
    (fun l hl ↦ hfloor b l hl.le) (by simpa only [hn] using hnoise b) (by simpa only [hn] using hbw)
  dsimp only at hch; rw [hn] at hch
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hd b) 2
  rw [mul_pow,mul_pow,sq_sqrt (by positivity)] at hsq
  change ⟪chord,(W n:RowVector d)-W (n-a b)⟫ ≤ η*‖chord‖+η*a b*(barF-(base-η*(v+L*u)))+
    η*(20*K*η*a b*u)+(‖(W n:RowVector d)-W (n-a b)‖^2+a b*η^2)/2 at hch
  change ⟪chord,(W n:RowVector d)-W (n-a b)⟫ ≤ η*‖chord‖+η*a b*(barF-base+η*(v+C*u))
  have hab : 0≤(a b:ℝ) := Nat.cast_nonneg _
  have hw := mul_le_mul_of_nonneg_right hC₂ (show 0≤η^2*(a b)*u by positivity)
  nlinarith only [hch,hsq,hw,mul_nonneg (sq_nonneg K) (show 0≤η^2*(a b)*u by positivity),
    mul_le_mul_of_nonneg_left hu (show 0≤η^2*(a b) by positivity)]

end LastIterate.Panel
