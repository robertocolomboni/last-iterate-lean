module
public import LastIterate.Levels.Envelope
public import LastIterate.Levels.Packing
/-! Literal pre-rounding coefficient in the source and the global
unit-sphere net, including directions not present in a sampled path. -/
public section
namespace LastIterate
open Set Real MeasureTheory Module
variable {Ω Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] {H : Set E} {μ : Measure Z} {loss : E → Z → ℝ} {η : ℝ}

theorem scale_comparison_exact (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η)
    (W : ℕ → Ω → H) {n j t : ℕ} (hj : 0<j) (hn : steepLag j (t+1)≤n) (w : Ω) :
    ‖scaleForecast o hη W n j t w-scaleForecast o hη W n j (t+1) w‖ ≤
      η*sqrt (steepLag j t)*scaleError o hη W n j (t+1) w ∧
    scaleResidual o (η := η) W n j t w ≤ scaleError o hη W n j (t+1) w +
      (48/255)*scaleResidual o (η := η) W n j (t+1) w := by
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
    have h₁ := o.short_residual_at_orbit hη (W u w).2 ha hk
    have h₂ := o.proxDisplacement_mono (mul_pos ha' hη)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le K k)) hη.le) X
    have h₃ := o.proxDisplacement_le_add_dist (mul_pos hk' hη) y (o.orbit η hη X a)
    have h₄ := h₃.trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) hdist)
    have haeq : (a:ℝ)=255*k := by exact_mod_cast (show a=255*k by dsimp [a];omega)
    have hcoef : 3*(k:ℝ)/a = 3/255 := by rw [haeq]; field_simp
    change o.proxDisplacement (k*η) y ≤ (3*k/a)*R+D at h₄
    have hRs : sqrt K=16*sqrt k := sqrt_steepLag_succ j t
    change o.proxDisplacement (k*η) y/(η*sqrt k) ≤ e+(48/255)*(R/(η*sqrt K))
    rw [hRs,div_le_iff₀ (mul_pos hη hroot)]
    rw [hcoef] at h₄
    refine h₄.trans_eq ?_
    rw [he];field_simp [hη.ne',hroot.ne'];ring


omit [ProperSpace E] in
theorem entire_direction_cover [FiniteDimensional ℝ E] {K : Set E} {r : ℝ} (hr : 0<r)
    (hK : ∀ x∈K, ‖x‖≤1) : ∃ s : Finset E,
    (∀ x∈s,x∈K) ∧ (s.card:ℝ)≤(1+2/r)^finrank ℝ E ∧ ∀ x∈K,∃ y∈s,‖x-y‖≤r := by
  classical
  let C := (1+2/r)^finrank ℝ E
  let A (j : ℕ) := ∃ s : Finset E,s.card=j ∧ (∀ x∈s,x∈K) ∧ ∀ x∈s,∀ y∈s,x≠y → r≤‖x-y‖
  have a0 : A 0 := ⟨∅,by simp,by simp,by simp⟩
  have ac {j : ℕ} (hj : A j) : (j:ℝ)≤C := by
    obtain ⟨s,rfl,hs,hsep⟩ := hj
    exact separated_direction_card s hr (fun x hx ↦ hK x (hs x hx)) hsep
  obtain ⟨s,hs,hmem,hsep⟩ := Nat.findGreatest_spec (n:=⌈C⌉₊) (Nat.zero_le _) a0
  refine ⟨s,hmem,separated_direction_card s hr (fun x hx ↦ hK x (hmem x hx)) hsep,?_⟩
  intro x hx
  by_contra! hmiss
  have hxs : x∉s := fun h ↦ by simpa using (hmiss x h).trans_le (by simp [hr.le] : ‖x-x‖≤r)
  have hnext : A (s.card+1) := by
    refine ⟨insert x s,Finset.card_insert_of_notMem hxs,?_,?_⟩
    · intro y hy; rcases Finset.mem_insert.mp hy with rfl|h; exact hx; exact hmem y h
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl|ha'
      · rcases Finset.mem_insert.mp hb with rfl|hb'
        · exact (hab rfl).elim
        · exact (hmiss b hb').le
      · rcases Finset.mem_insert.mp hb with hbe|hb'
        · subst b
          rw [norm_sub_rev]; exact (hmiss a ha').le
        · exact hsep a ha' b hb' hab
  have hn : s.card+1≤⌈C⌉₊ := by exact_mod_cast (ac hnext).trans (Nat.le_ceil C)
  have ha := Nat.le_findGreatest hn hnext
  omega

end LastIterate

