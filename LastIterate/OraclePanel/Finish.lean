module
public import LastIterate.OraclePanel.Chord
public import LastIterate.Panel.LocalFinish
/-! Transfer the oracle sign counts to the paper's exact terminal assertions. -/
@[expose] public section
namespace LastIterate.OraclePanel
open Set MeasureTheory ProbabilityTheory Real Panel Signs
open scoped BigOperators RealInnerProductSpace
variable {d k r n : ℕ} {H : Set (RowVector d)}

theorem finish_oracle (F : RowVector d → ℝ) (W : ℕ → H) (X : ℕ → Packet d k)
    (w : Fin k → H) (g : RowVector d) (b₀ : ℝ)
    {η γ C L K v u base : ℝ} (hη : 0<η) (hγ : 0<γ) (hv : 0≤v) (hu : 2≤u)
    (hL : 1≤L) (hC₁ : 32*L ≤ C) (hC₂ : L+20*K+K^2+1 ≤ C)
    (a : Fin r → ℕ) (han : ∀ b,a b≤n)
    (hstep : ∀ b,∀ l<a b,∀ i, 2*η*(⟪(X (n-a b+l)).1,(W (n-a b+l):RowVector d)-w i⟫-
      (X (n-a b+l)).2 i) ≤ ‖(W (n-a b+l):RowVector d)-w i‖^2-
        ‖(W (n-a b+l+1):RowVector d)-w i‖^2+η^2)
    (hfloor : ∀ b,∀ l≤a b, base-η*(v+L*u) ≤ b₀+⟪(W (n-a b+l):RowVector d),g⟫)
    (hfinal : base-η*(v+L*u) ≤ b₀+⟪(W n:RowVector d),g⟫)
    (hd : ∀ b,‖(W n:RowVector d)-W (n-a b)‖ ≤ K*η*sqrt (a b*u))
    (hnoise : ∀ b, -(20*K*η*a b*u) ≤ ∑ l∈Finset.range (a b),
      ⟪(X (n-a b+l)).1-g,(W (n-a b+l):RowVector d)-W n⟫)
    (hcount : ((Finset.univ.filter fun b:Fin r ↦ base+32*(η*(v+L*u))/γ < F (W (n-a b))).card:ℝ) < γ*r)
    (hsign : ∀ p β, (∀ i,0≤β i) → γ*r ≤ weakPassCount (fun b ↦ ∑ l∈Finset.range (a b),
      centered g (fun i ↦ F (w i)-(b₀+⟪(w i:RowVector d),g⟫)) (X (n-a b+l)))
      (panelPack p β) (OraclePanel.cap g (fun i ↦ F (w i)-(b₀+⟪(w i:RowVector d),g⟫)) p β)) :
    LocalConclusions F η γ C v u base (W n) a w (fun b ↦ W (n-a b)) := by
  classical
  let cap := base+η*(C*(v+u)/γ)
  let bad := Finset.univ.filter fun b:Fin r ↦ cap < F (W (n-a b))
  let ok := Finset.univ.filter fun b:Fin r ↦ F (W (n-a b)) ≤ cap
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
    have he := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun b:Fin r ↦ F (W (n-a b))≤cap)
    exact_mod_cast (show ok.card+bad.card=r by simpa [ok,bad] using he)
  refine ⟨by change (1-γ)*r < (ok.card:ℝ); linarith only [hbad,hsplit],?_⟩
  intro β hβ hsβ barF chord hbar
  let θ := panelPack chord β
  have hlow : barF ≤ b₀+⟪(W n:RowVector d),g⟫ :=
    (hbar.trans (by nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hu₀) hη.le])).trans hfinal
  have hcap := cap_qualifying g b₀ F (fun i ↦ (w i:RowVector d)) (W n) β hsβ hlow
  change OraclePanel.cap g (fun i ↦ F (w i)-(b₀+⟪(w i:RowVector d),g⟫)) chord β = ‖chord‖ at hcap
  let S b := ∑ l∈Finset.range (a b),centered g (fun i ↦ F (w i)-(b₀+⟪(w i:RowVector d),g⟫)) (X (n-a b+l))
  let good := Finset.univ.filter fun b ↦ -‖chord‖ ≤ ⟪θ,S b⟫
  have hsg : γ*r ≤ (good.card:ℝ) := by
    simpa only [weakPassCount_eq_card,hcap] using hsign chord β hβ
  have hx : ¬ good ⊆ bad := fun hsub ↦ not_lt_of_ge (Nat.cast_le.mpr (Finset.card_le_card hsub)) (hbad.trans_le hsg)
  obtain ⟨b,hbg,hbb⟩ := Finset.not_subset.mp hx
  have hn : n-a b+a b=n := Nat.sub_add_cancel (han b)
  have hbw : -‖chord‖ ≤ ⟪θ,∑ l∈Finset.range (a b),centered g (fun i ↦ F (w i)-(b₀+⟪(w i:RowVector d),g⟫)) (X (n-a b+l))⟫ := (Finset.mem_filter.mp hbg).2
  rw [inner_sum] at hbw
  refine ⟨b,le_of_not_gt (fun he ↦ hbb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)),?_⟩
  have hch := packet_chord η hη.le (fun t ↦ (W t:RowVector d)) X (fun i ↦ (w i:RowVector d)) β hβ hsβ
    F b₀ g (s:=n-a b) (j:=a b) (base-η*(v+L*u)) (20*K*η*a b*u) (hstep b)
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

end LastIterate.OraclePanel
