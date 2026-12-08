module

public import LastIterate.Forecast.Schedule

/-! Deterministic accumulation of block variation. -/

public section
namespace LastIterate
open Set Real MeasureTheory

/-- Energy form of unwinding the half-contraction. This retains the single
initial residual in a geometrically weighted *linear* error term. -/
theorem forecast_geometric_energy (R e : ℕ → ℝ) (L : ℕ)
    (he : ∀ i, 0 ≤ e i) (hstep : ∀ i, i+1<L → R (i+1) ≤ 16*e i + (1/2)*R i) :
    ∑ i ∈ Finset.range L, (R i*e i + (e i)^2) ≤
      514*∑ i ∈ Finset.range L, (e i)^2 +
        R 0*∑ i ∈ Finset.range L, (1/2:ℝ)^i*e i := by
  let q := fun i : ℕ ↦ (1/2:ℝ)^i*R 0
  let a := fun i ↦ if i<L then max (R i-q i) 0 else 0
  have h₀ (i) : 0 ≤ a i := by dsimp [a]; split <;> simp
  have ha₀ : a 0=0 := by simp [a,q]
  have hA (i) (hi : i<L) : R i ≤ a i+q i := by
    have hh : R i-q i ≤ a i := by simp [a,hi]
    linarith only [hh]
  have hc (i) : a (i+1) ≤ (1/2)*a i+16*e i := by
    have hpos : 0 ≤ (1/2)*a i+16*e i := by positivity [h₀ i,he i]
    by_cases hi : i+1<L
    · have hh := hstep i hi
      have h1 := hA i (by omega)
      have hq : q (i+1) = (1/2)*q i := by dsimp [q];rw [pow_succ];ring
      rw [show a (i+1) = max (R (i+1)-q (i+1)) 0 by simp [a,hi],hq]
      exact max_le (by linarith only [hh,h1]) hpos
    · simpa [a,hi] using hpos
  have hsq (i) : 2*(a (i+1))^2 ≤ (a i)^2+1024*(e i)^2 := by
    have h := pow_le_pow_left₀ (h₀ (i+1)) (hc i) 2
    nlinarith only [h,sq_nonneg (a i-32*e i)]
  have ht (l : ℕ) : ∑ i ∈ Finset.range l, (a i)^2 + 2*(a l)^2 ≤
      1024*∑ i ∈ Finset.range l, (e i)^2 := by
    induction l with
    | zero => simp [ha₀]
    | succ l ih => simp only [Finset.sum_range_succ];linarith only [ih,hsq l]
  have hcross (i) (hi : i∈Finset.range L) :
      R i*e i + (e i)^2 ≤ ((a i)^2+3*(e i)^2)/2 + R 0*((1/2:ℝ)^i*e i) := by
    have h := mul_le_mul_of_nonneg_right (hA i (Finset.mem_range.mp hi)) (he i)
    dsimp [q] at h
    nlinarith only [h,sq_nonneg (a i-e i)]
  refine (Finset.sum_le_sum hcross).trans ?_
  simp only [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
  linarith only [ht L,sq_nonneg (a L),Finset.sum_nonneg (fun i (_ : i∈Finset.range L) ↦ sq_nonneg (e i))]

/-- Deterministic lemma for a real-valued function on consecutive calendar
intervals: globally maximal absolute variation is bounded by the sum of
the local variations. Handles the empty partition. -/
theorem variation_chain (V : ℕ → ℝ) (u : ℕ → ℕ) (B : ℕ → ℝ) (L : ℕ)
    (hu : ∀ i < L, u i ≤ u (i+1)) (hB : ∀ i, 0 ≤ B i)
    (hb : ∀ i < L, ∀ t, u i ≤ t → t ≤ u (i+1) → |V t-V (u i)| ≤ B i) :
    ∀ t, u 0 ≤ t → t ≤ u L → |V t-V (u 0)| ≤ ∑ i ∈ Finset.range L, B i := by
  induction L with
  | zero =>
    intro t ht hl
    simp [le_antisymm hl ht]
  | succ L ih =>
    intro t ht hlast
    have hprev := ih (fun i hi ↦ hu i (by omega)) (fun i hi ↦ hb i (by omega))
    rw [Finset.sum_range_succ]
    by_cases h : t ≤ u L
    · exact (hprev t ht h).trans (le_add_of_nonneg_right (hB L))
    · have hstart' (q : ℕ) (hq : q ≤ L) : u 0 ≤ u q := by
        induction q with
        | zero => exact le_rfl
        | succ q ih => exact (ih (by omega)).trans (hu q (by omega))
      have hstart := hstart' L le_rfl
      have h₁ := hprev (u L) hstart le_rfl
      have h₂ := hb L (by omega) t (by omega) hlast
      have htri := abs_add_le (V t-V (u L)) (V (u L)-V (u 0))
      rw [sub_add_sub_cancel] at htri
      linarith only [htri,h₁,h₂]

variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

@[expose] noncomputable def variationBlockError (o : ProxObjective H (populationRisk μ loss))
    (hη : 0 < η) (W : ℕ → Ω → H) (s j N i : ℕ) (ω : Ω) : ℝ :=
  let K := variationLag j N
  intervalError o hη W (s+(N-K i)) (K i-K (i+1)) (K i) ω

/-- Partition and pathwise estimate for the actual forecast process. The
two remaining random sums use errors on disjoint chronological intervals. -/
theorem forecast_variation_path (o : ProxObjective H (populationRisk μ loss)) (hη : 0 < η)
    (W : ℕ → Ω → H) (s : ℕ) {j N : ℕ} (hj : 0 < j) (hjN : j ≤ N) :
    ∃ L : ℕ, let K := variationLag j N
      K L=j ∧ (L:ℝ) ≤ 1 + log ((N:ℝ)/j) / log 128 ∧
      (∀ i < L, j ≤ K (i+1) ∧ K (i+1)<K i ∧ K i ≤ N) ∧
      ∀ ω, let e := fun i ↦ variationBlockError o hη W s j N i ω
        forecastVariation o hη W (s+N) s (N-j) ω ≤
          6144*(514*∑ i ∈ Finset.range L, (e i)^2 +
            scaledResidual o η N (W s ω)*∑ i ∈ Finset.range L, (1/2:ℝ)^i*e i) := by
  obtain ⟨L,hend,hs,hlen⟩ := exists_variation_partition hj hjN
  let K := variationLag j N
  let u := fun i ↦ s+(N-K i)
  have hK₀ : K 0=N := rfl
  have hsmall (i : ℕ) (hi : i≤L) : K i ≤ N := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (hs i (by omega)).2.1.le.trans (ih (by omega))
  have hu (i) (hi : i<L) : u i ≤ u (i+1) := by
    have hh : K (i+1)<K i := (hs i hi).2.1
    dsimp [u];omega
  have hadd (i) (hi : i<L) : u i + (K i-K (i+1)) = u (i+1) := by
    have hh : K (i+1)<K i := (hs i hi).2.1
    have := hsmall i hi.le
    dsimp [u];omega
  refine ⟨L,hend,hlen,fun i hi ↦ ⟨(hs i hi).1,(hs i hi).2.1,hsmall i hi.le⟩,?_⟩
  intro ω e
  let R := fun i ↦ scaledResidual o η (K i) (W (u i) ω)
  have hE (i) : 0 ≤ e i :=
    div_nonneg ((trackingError_ge_iff o hη W _ _ _ _).mpr ⟨0,Nat.zero_le _,norm_nonneg _⟩) (by positivity)
  have hR (i) : 0 ≤ R i := by
    dsimp [R,scaledResidual]
    by_cases hh : 0<K i
    · rw [o.proxDisplacement_eq (mul_pos (Nat.cast_pos.mpr hh) hη)]
      positivity
    · simp [show K i=0 by omega]
  have hcon (i) (hi : i+1<L) : R (i+1) ≤ 16*e i + (1/2)*R i := by
    obtain ⟨hl,ht⟩ := (hs i (by omega)).2.2.2 hi
    have h := forecast_interval_contract o hη W (u i) (hj.trans_le (hs i (by omega)).1) hl ht ω
    change scaledResidual o η (K (i+1)) (W (u i+(K i-K (i+1))) ω) ≤ _ at h
    rwa [hadd i (by omega)] at h
  let B := fun i ↦ 6144*(R i*e i+(e i)^2)
  have hb (i) (hi : i<L) (t : ℕ) (hat : u i≤t) (hbt : t≤u (i+1)) :
      |forecastValue o hη W (s+N) t ω - forecastValue o hη W (s+N) (u i) ω| ≤ B i := by
    obtain ⟨hjk,hlt,hsize,_⟩ := hs i hi
    have hh := forecast_interval_variation o hη W (u i) (hj.trans_le hjk) hlt.le hsize ω
    change forecastVariation o hη W (u i+K i) (u i) (K i-K (i+1)) ω ≤ B i at hh
    rw [show u i+K i=s+N by dsimp [u];have := hsmall i hi.le;omega] at hh
    have hval (q) (hq : q≤K i-K (i+1)) :
        |forecastValue o hη W (s+N) (u i+q) ω - forecastValue o hη W (s+N) (u i) ω| ≤ B i :=
      (Finset.le_sup' _ (s := Finset.range (K i-K (i+1)+1)) (by simpa using hq)).trans hh
    have hz := hval (t-u i) (by have := hadd i hi;omega)
    rwa [Nat.add_sub_of_le hat] at hz
  have hu₀ : u 0=s := by simp [u,hK₀]
  have huL : u L=s+(N-j) := by change s+(N-K L)=_;rw [show K L=j from hend]
  have hchain := variation_chain (fun t ↦ forecastValue o hη W (s+N) t ω) u B L hu
    (fun i ↦ by dsimp [B]; positivity [hR i,hE i]) hb
  rw [hu₀,huL] at hchain
  apply Finset.sup'_le
  intro t ht
  have ht' : t ≤ N-j := by simpa using ht
  have h := hchain (s+t) (by omega) (by omega)
  have hEbound := forecast_geometric_energy R e L hE hcon
  change _ ≤ ∑ i ∈ Finset.range L, 6144*(R i*e i+(e i)^2) at h
  rw [← Finset.mul_sum] at h
  change _ ≤ 6144*(514*_+scaledResidual o η N (W s ω)*_)
  have hr0 : R 0=scaledResidual o η N (W s ω) := by simp [R,hK₀,hu₀]
  rw [← hr0]
  exact h.trans (mul_le_mul_of_nonneg_left hEbound (by norm_num))

end LastIterate
