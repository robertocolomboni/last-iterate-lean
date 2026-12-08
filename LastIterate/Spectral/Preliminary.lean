module
public import LastIterate.Spectral.ShrunkGrid
public import LastIterate.Spectral.Profile
/-! Preliminary source cut with its entry severity, using the signed
harmonic prefix and the genuine single-grid argument on the selected aperture. -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement Refined
open scoped BigOperators Classical
@[expose] noncomputable def preConstant : ℝ := 10+oneCost+5*radiusK+1/(2*lookBeta)
theorem pre_constant_parts :
    0≤oneCost ∧ 0≤radiusK ∧ 0≤1/(2*lookBeta) ∧ 5≤preConstant := by
  have hK : 0≤radiusK := sq_nonneg _
  have hL : 0≤radiusL := by unfold radiusL;positivity
  have hC : 0≤oneCost := mul_nonneg (by norm_num) (energy_factor_nonneg zero_le_one hK hL)
  have hB : 0≤1/(2*lookBeta) := by positivity [lookBeta_pos]
  exact ⟨hC,hK,hB,by dsimp [preConstant];linarith only [hK,hC,hB]⟩

variable {Ω Z : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)} {loss : Euc d → Z → ℝ} {η : ℝ}
    {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}

theorem tower_add (G : Filtration ℕ mΩ) {s t : ℕ} (hst : s≤t) {A B : Ω → ℝ}
    (hi : Integrable B P) (c : ℝ) (hb : ∀ᵐ w ∂P,P[A|G t] w-B w≤c) :
    ∀ᵐ w ∂P,P[A|G s] w-P[B|G s] w≤c := by
  let C : Ω → ℝ := fun _ ↦ c
  have hh := condExp_mono (m:=G s) integrable_condExp (hi.add (integrable_const c))
    (g:=B+C) (hb.mono fun w h ↦ by change _≤B w+c;linarith only [h])
  filter_upwards [hh,condExp_condExp_of_le (f:=A) (μ:=P) (G.mono hst) (G.le t),condExp_add hi (integrable_const c) (G s)] with w e ht he
  change P[P[A|G t]|G s] w≤P[B+C|G s] w at e
  rw [ht,he,Pi.add_apply,condExp_const (G.le s)] at e
  linarith only [e]

theorem preliminary (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hd : 0<d) {s h l : ℕ}
    (hh : 0<h) (hl : 0<l) (hn : s+h≤n) :
    let k := h+l
    let T := log ((k:ℝ)/l)
    ∀ᵐ w ∂P,P[value o η W (s+h) l | run.filtration s] w-value o η W s k w ≤
      η*preConstant*(1+severity o η W s k w+profile d T) := by
  intro k T
  let A := severity o η W s k
  let F := run.filtration
  let V := value o η W
  let g := profile d T
  have hk : k=h+l := rfl
  have hlR : 0<(l:ℝ) := Nat.cast_pos.mpr hl
  have hdR : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hT : 0≤T := log_nonneg ((one_le_div hlR).mpr (by exact_mod_cast (show l≤k by omega)))
  have hg := (profile_pos_le hdR hT).1
  have hA w : 0≤A w := by dsimp only [A];rw [severity_sq]; positivity
  obtain ⟨hone,hK,hβ,hfive⟩ := pre_constant_parts
  by_cases hw : 2≤T/d
  · have hhl : l≤h := by
      by_contra! hz
      have hratio : (k:ℝ)/l≤2 := (div_le_iff₀ hlR).mpr (by exact_mod_cast (show k≤2*l by omega))
      have ht' : T≤1 := (log_le_log (by positivity [show 0<(k:ℝ) by exact_mod_cast (show 0<k by omega)]) hratio).trans
        (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      have hw' := (le_div_iff₀ hdR).mp hw
      linarith only [ht',hw',(Nat.one_le_cast.mpr hd : (1:ℝ)≤d)]
    have hac m (hmp : 0<m) (hm : m≤h) :
        ∀ᵐ w ∂P,shrink h (A w)=m →
        P[V (s+h) l|F s] w-V s k w≤η*preConstant*(1+A w+g) := by
      let t := s+(h-m)
      have ht : t=s+h-m := by dsimp [t];omega
      have he : t+m=s+h := by dsimp [t];omega
      have hfront := elementary_segment run p o hη (s:=s) (h:=h-m) (k:=k) (by omega) (by omega)
      rw [show k-(h-m)=l+m by omega] at hfront
      have hratio : (k:ℝ)/(l+m:ℕ)≤(h:ℝ)/m := by
        apply (div_le_div_iff₀ (by exact_mod_cast (show 0<l+m by omega)) (Nat.cast_pos.mpr hmp)).mpr
        rw [hk];push_cast;nlinarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm : (m:ℝ)≤h) hlR.le]
      have hlog := log_le_log (by positivity [show 0<(k:ℝ) by exact_mod_cast (show 0<k by omega)] : 0<(k:ℝ)/(l+m:ℕ)) hratio
      have hcheap : ∀ᵐ w ∂P,shrink h (A w)=m → P[V t (l+m)|F s] w-V s k w≤η*(1+(1/(2*lookBeta))*A w) := by
        filter_upwards [hfront] with w hcost
        intro hcell
        have hsl := shrink_log (hA w) hh
        rw [hcell] at hsl
        have hz := log_le_sub_one_of_pos (by positivity [hA w] : 0<1+A w)
        have hb := mul_le_mul_of_nonneg_left (show log (1+A w)≤A w by linarith only [hz]) hβ
        exact hcost.trans (mul_le_mul_of_nonneg_left (by linarith only [hlog,hsl,hb,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) hη.le)
      have htail : ∀ᵐ w ∂P,shrink h (A w)=m →
          P[V (s+h) l|F s] w-P[V t (l+m)|F s] w≤η*(1+5*radiusK+oneCost*(1+g)) := by
        by_cases hlm : l≤m
        · have hTm : log ((m:ℝ)/l)≤T := log_le_log (by positivity [(Nat.cast_pos.mpr hmp : 0<(m:ℝ))])
              (div_le_div_of_nonneg_right (by exact_mod_cast (show m≤k by omega)) hlR.le)
          have hb := shrunk_bridge run p o hη hh (show h≤k by omega) (show k≤2*h by omega) hn hm hmp hlm
          have hg' := shrunk_grid run p o hη hd hh (show h≤k by omega) (show k≤2*h by omega) hn hm hl hlm hTm hw
          filter_upwards [hb,hg'] with w e f
          intro hc
          rw [ht]
          have e' := e hc
          have f' := f hc
          change P[V (s+h) m|F s] w-P[V (s+h-m) (l+m)|F s] w≤_ at e'
          change P[V (s+h) l|F s] w-P[V (s+h) m|F s] w≤η*oneCost*(1+g) at f'
          linarith only [e',f',hη.le]
        · have hrem := elementary_segment run p o hη (s:=t) (h:=m) (k:=l+m) (by omega) (he ▸ hn)
          rw [Nat.add_sub_cancel,he] at hrem
          have hrem' := tower_add F (by dsimp [t];omega : s≤t)
            (value_integrable run p o hη (show t≤n by omega) (show 0<l+m by omega)) _ hrem
          have hl2 : log (((l+m:ℕ):ℝ)/l)≤1 :=
            (log_le_log (by positivity) (show ((l+m:ℕ):ℝ)/l≤2 from (div_le_iff₀ hlR).mpr (by exact_mod_cast (show l+m≤2*l by omega)))).trans
              (by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
          exact hrem'.mono fun w hw _ ↦ hw.trans (mul_le_mul_of_nonneg_left
            (by linarith only [hl2,hK,mul_nonneg hone (show 0≤1+g by linarith only [hg])]) hη.le)
      filter_upwards [hcheap,htail] with w ha hb
      intro hc
      have ha' := ha hc
      have hb' := hb hc
      have hscalar : 1+1/(2*lookBeta)*A w+(1+5*radiusK+oneCost*(1+g))≤preConstant*(1+A w+g) := by
        unfold preConstant
        nlinarith only [hg,hA w,hK,hone,hβ,mul_nonneg hone (hA w),mul_nonneg hK (hA w),mul_nonneg hK hg,mul_nonneg hβ hg]
      linarith only [ha',hb',mul_le_mul_of_nonneg_left hscalar hη.le]
    have hall m : ∀ᵐ w ∂P, 0<m → m≤h → shrink h (A w)=m → P[V (s+h) l|F s] w-V s k w≤η*preConstant*(1+A w+g) := by
      by_cases hp : 0<m ∧ m≤h
      · exact (hac m hp.1 hp.2).mono fun _ he _ _ ↦ he
      · exact .of_forall fun _ h₁ h₂ ↦ (hp ⟨h₁,h₂⟩).elim
    filter_upwards [ae_all_iff.mpr hall] with w hw'
    exact hw' _ (shrink_geom (hA w) hh).1 (shrink_geom (hA w) hh).2.1 rfl
  · have hbase := elementary_segment run p o hη (s:=s) (h:=h) (k:=k) (by omega) hn
    rw [show k-h=l by omega] at hbase
    have hs := small_profile hdR hT (le_of_not_ge hw)
    have hsmall : T≤5*g := hs.trans (mul_le_mul_of_nonneg_right (by linarith only [exp_one_lt_three.le]) hg)
    filter_upwards [hbase] with w he
    refine he.trans ((mul_le_mul_of_nonneg_left (hsmall.trans ?_) hη.le).trans_eq (mul_assoc ..).symm)
    exact (mul_le_mul_of_nonneg_right hfive hg).trans (mul_le_mul_of_nonneg_left (by linarith only [hA w]) (by linarith only [hfive]))
end LastIterate.Spectral
