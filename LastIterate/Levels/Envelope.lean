module

public import LastIterate.Levels.Scales

/-! The genuine geometrically reweighted maximum of tracking errors and
its deterministic outermost entry. The integer powers 2^t and 16^t are
B^(t theta) and B^(t/2) for B=256 and theta=1/8. -/

public section
namespace LastIterate
open Set Real MeasureTheory

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

@[expose] noncomputable def scaleForecast (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n j t : ℕ) (w : Ω) : E :=
  o.orbit η hη (W (n-steepLag j t) w) (steepLag j t)

@[expose] noncomputable def scaleResidual (o : ProxObjective H (populationRisk μ loss))
    (W : ℕ → Ω → H) (n j t : ℕ) (w : Ω) : ℝ :=
  scaledResidual o η (steepLag j t) (W (n-steepLag j t) w)

@[expose] noncomputable def scaleError (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n j : ℕ) (a : ℕ) (w : Ω) : ℝ :=
  match a with
  | 0 => intervalError o hη W (n-j) (j/2) j w
  | t+1 => intervalError o hη W (n-steepLag j (t+1)) (steepLag j (t+1)-steepLag j t) (steepLag j t) w

@[expose] noncomputable def scaleRandomEntry (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n j a : ℕ) (w : Ω) : ℝ := scaleError o hη W n j a w/(2:ℝ)^(a-1)

@[expose] noncomputable def scaleDetEntry (η : ℝ) (n m : ℕ) : ℝ :=
  16*(2/(η*sqrt n))/(2:ℝ)^m

@[expose] noncomputable def scaleEnvelope (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n j m : ℕ) (w : Ω) : ℝ :=
  max (scaleDetEntry η n m) ((Finset.range (m+1)).sup' Finset.nonempty_range_add_one
    (fun a ↦ scaleRandomEntry o hη W n j a w))

theorem scaleRandomEntry_le (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n j m : ℕ) {a : ℕ} (ha : a≤m) (w : Ω) :
    scaleRandomEntry o hη W n j a w ≤ scaleEnvelope o hη W n j m w :=
  (Finset.le_sup' (fun i ↦ scaleRandomEntry o hη W n j i w) (s := Finset.range (m+1))
    (by simpa using ha)).trans (le_max_right ..)

theorem scaleError_le (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n j m : ℕ) {a : ℕ} (ha : a≤m) (w : Ω) :
    scaleError o hη W n j a w ≤ scaleEnvelope o hη W n j m w*2^(a-1) :=
  (div_le_iff₀ (by positivity)).mp (scaleRandomEntry_le o hη W n j m ha w)

theorem scaleEnvelope_nonneg (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) (n j m : ℕ) (w : Ω) : 0≤scaleEnvelope o hη W n j m w :=
  (show 0≤scaleDetEntry η n m by dsimp [scaleDetEntry];positivity).trans (le_max_left ..)

theorem scale_comparison (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {n j t : ℕ} (hj : 0<j) (hn : steepLag j (t+1)≤n) (w : Ω) :
    ‖scaleForecast o hη W n j t w-scaleForecast o hη W n j (t+1) w‖ ≤
      η*sqrt (steepLag j t)*scaleError o hη W n j (t+1) w ∧
    scaleResidual o (η := η) W n j t w ≤ scaleError o hη W n j (t+1) w +
      (1/4)*scaleResidual o (η := η) W n j (t+1) w := by
  let k := steepLag j t
  let K := steepLag j (t+1)
  let u := n-K
  let a := K-k
  let X := (W u w:E)
  let y := (W (n-k) w:E)
  have hK : K=256*k := steepLag_succ j t
  have hk : 0<k := Nat.mul_pos (by positivity) hj
  have hk' : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have hK' : 0<(K:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : 0<a := by dsimp [a];omega
  have ha' : 0<(a:ℝ) := Nat.cast_pos.mpr ha
  have heu : u+a=n-k := by dsimp [u,a];change K≤n at hn;omega
  have hsum : a+k=K := by dsimp [a];omega
  have hroot := sqrt_pos.mpr hk'
  let D := trackingError o hη W u a w
  let e := scaleError o hη W n j (t+1) w
  have he : D=η*sqrt k*e := (mul_div_cancel₀ D (mul_pos hη hroot).ne').symm
  have hdist : ‖y-o.orbit η hη X a‖≤D := by
    have hh := (trackingError_ge_iff o hη W u a w _).mpr ⟨a,le_rfl,le_rfl⟩
    rwa [heu] at hh
  constructor
  · have H := (o.orbit_contraction hη y (o.orbit η hη X a) k).trans hdist
    rwa [o.orbit_shift,hsum,he] at H
  · let R := o.proxDisplacement (K*η) X
    have hR : 0≤R := by dsimp [R];rw [o.proxDisplacement_eq (mul_pos hK' hη)];positivity
    have h₁ := o.short_residual_at_orbit hη (W u w).2 ha hk
    have h₂ := o.proxDisplacement_mono (mul_pos ha' hη)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le K k)) hη.le) X
    have h₃ := o.proxDisplacement_le_add_dist (mul_pos hk' hη) y (o.orbit η hη X a)
    have h₄ := h₃.trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) hdist)
    have haeq : (a:ℝ)=255*k := by exact_mod_cast (show a=255*k by dsimp [a];omega)
    have hcoef : 3*(k:ℝ)/a ≤ 1/64 := (div_le_iff₀ ha').mpr (by rw [haeq];linarith)
    change o.proxDisplacement (k*η) y ≤ (3*k/a)*R+D at h₄
    have hRs : sqrt K=16*sqrt k := sqrt_steepLag_succ j t
    change o.proxDisplacement (k*η) y/(η*sqrt k) ≤ e+(1/4)*(R/(η*sqrt K))
    rw [hRs,div_le_iff₀ (mul_pos hη hroot)]
    refine h₄.trans ((add_le_add_left (mul_le_mul_of_nonneg_right hcoef hR) D).trans_eq ?_)
    rw [he];field_simp [hη.ne',hroot.ne'];ring

theorem scale_outer_residual (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {n j m : ℕ} (hj : 0<j) (hn₀ : 0<n) (hn : n<steepLag j (m+1))
    (hdiam : ∀ x∈H, ∀ y∈H, ‖x-y‖≤2) (w : Ω) :
    scaleResidual o (η := η) W n j m w ≤ 16*(2/(η*sqrt n)) := by
  let K := steepLag j m
  have hk : 0<K := Nat.mul_pos (by positivity) hj
  have hk' : 0<(K:ℝ) := Nat.cast_pos.mpr hk
  have hr := sqrt_pos.mpr hk'
  have hnr := sqrt_pos.mpr (Nat.cast_pos.mpr hn₀ : 0<(n:ℝ))
  have hroots : sqrt n ≤ 16*sqrt K :=
    (sqrt_le_sqrt (Nat.cast_le.mpr hn.le)).trans_eq (sqrt_steepLag_succ j m)
  let x := W (n-K) w
  have ht := mul_pos hk' hη
  have hR := hdiam x x.2 (o.prox (K*η) ht x) (o.prox_spec ht x).1
  change o.proxDisplacement (K*η) x/(η*sqrt K) ≤ _
  rw [o.proxDisplacement_eq ht]
  refine (div_le_div_of_nonneg_right hR (mul_pos hη hr).le).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hη hr) (mul_pos hη hnr)]
  nlinarith only [mul_le_mul_of_nonneg_left hroots hη.le]

/-- Backward iteration: 1/4 times the next geometric weight is 1/2
times the current one. No union bound over the number of lag groups. -/
theorem scale_initial_residual (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {n j m : ℕ} (hj : 0<j) (hm : steepLag j m≤n) (hn : n<steepLag j (m+1))
    (hdiam : ∀ x∈H, ∀ y∈H, ‖x-y‖≤2) (w : Ω) :
    scaleResidual o (η := η) W n j 0 w ≤ 2*scaleEnvelope o hη W n j m w := by
  let U := scaleEnvelope o hη W n j m w
  let R := fun t ↦ scaleResidual o (η := η) W n j t w
  have hU : 0≤U := scaleEnvelope_nonneg o hη W n j m w
  have hterm := scale_outer_residual o hη W hj (show 0<n from
    (Nat.mul_pos (by positivity) hj : 0<steepLag j m).trans_le hm) hn hdiam w
  have hdet : scaleDetEntry η n m ≤ U := le_max_left ..
  have hb : R m ≤ 2*U*2^m := by
    have hh := (div_le_iff₀ (by positivity)).mp hdet
    change 16*(2/(η*sqrt n)) ≤ U*2^m at hh
    exact (hterm.trans hh).trans (by nlinarith only [mul_nonneg hU (show 0≤(2:ℝ)^m by positivity)])
  have hbound (i : ℕ) (hi : i≤m) : R (m-i)≤2*U*2^(m-i) := by
    induction i with
    | zero => simpa using hb
    | succ i ih =>
      let t := m-(i+1)
      have ht : t+1=m-i := by dsimp [t];omega
      have ht' : t+1≤m := by omega
      have hstep := (scale_comparison o hη W hj (((steepLag_mono j) ht').trans hm) w).2
      have he := scaleError_le o hη W n j m ht' w
      change scaleError o hη W n j (t+1) w ≤ U*2^(t+1-1) at he
      rw [Nat.add_sub_cancel] at he
      change R t ≤ _ + (1/4)*R (t+1) at hstep
      have hp := ih (by omega)
      rw [← ht,pow_succ] at hp
      change R t ≤ 2*U*2^t
      linarith only [hstep,he,hp]
  simpa using hbound m le_rfl

/-- The forecast at any coarser date remains within a geometric sum of
the forecast at the base date, on paths with the given envelope. -/
theorem scale_forecast_travel (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {n j m a : ℕ} (hj : 0<j) (hm : steepLag j m≤n) (ha : a≤m) (w : Ω) :
    ‖scaleForecast o hη W n j a w-scaleForecast o hη W n j 0 w‖ ≤
      η*sqrt j*scaleEnvelope o hη W n j m w * (32:ℝ)^a := by
  let v := fun i ↦ scaleForecast o hη W n j i w
  let U := scaleEnvelope o hη W n j m w
  let d := η*sqrt j*U
  have hU : 0≤U := scaleEnvelope_nonneg o hη W n j m w
  have hd : 0≤d := by dsimp [d];positivity
  change ‖v a-v 0‖ ≤ d*32^a
  induction a with
  | zero => simpa using hd
  | succ a ih =>
    have hstep := (scale_comparison o hη W hj (((steepLag_mono j) ha).trans hm) w).1
    have he := scaleError_le o hη W n j m ha w
    rw [Nat.add_sub_cancel] at he
    rw [sqrt_steepLag] at hstep
    change ‖v a-v (a+1)‖ ≤ _ at hstep
    rw [norm_sub_rev] at hstep
    have hh := hstep.trans (mul_le_mul_of_nonneg_left he (by positivity))
    have heq : η*((16:ℝ)^a*sqrt j)*(U*2^a) = d*32^a := by
      dsimp [d]
      rw [show (32:ℝ)=(16:ℝ)*2 by norm_num,mul_pow]
      ring
    rw [heq] at hh
    have htri := norm_sub_le_norm_sub_add_norm_sub (v (a+1)) (v a) (v 0)
    rw [pow_succ]
    linarith only [htri,hh,ih (by omega),mul_nonneg hd (show 0≤(32:ℝ)^a by positivity)]

end LastIterate
