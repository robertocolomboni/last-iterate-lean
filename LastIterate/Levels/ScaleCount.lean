module

public import LastIterate.Levels.Direction
public import LastIterate.Levels.Packing

/-! Counting dyadic lag groups in one angular cell and over the entire
finite-dimensional sphere cover. -/

public section
namespace LastIterate
open Set Real Module

theorem visit_group_card_of_ratio {n k : ℕ} (s : Finset ℕ) (hs : s⊆visitGroups n)
    (hr : ∀ j∈s, ∀ J∈s, J≤2^k*j) : s.card≤k+2 := by
  classical
  let T := (Finset.range (n+1)).filter (fun t ↦ 2^t∈s)
  have hsub : s⊆insert n (T.image (fun t ↦ 2^t)) := by
    intro j hj
    have hg := hs hj
    rcases Finset.mem_insert.mp hg with he | he
    · exact Finset.mem_insert.mpr (Or.inl he)
    · obtain ⟨_,t,ht,rfl⟩ := Finset.mem_filter.mp he
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨t,Finset.mem_filter.mpr ⟨by simpa using ht,hj⟩,rfl⟩))
  have hT : T.card≤k+1 := by
    by_cases hne : T.Nonempty
    · let t := T.min' hne
      have ht : t∈T := T.min'_mem hne
      have hcont : T⊆Finset.Icc t (t+k) := by
        intro r hR
        have hb := hr _ (Finset.mem_filter.mp ht).2 _ (Finset.mem_filter.mp hR).2
        rw [← pow_add] at hb
        have hb' : r≤k+t := by
          by_contra! hh
          exact (Nat.pow_lt_pow_right (by decide : 1<2) hh).not_ge hb
        exact Finset.mem_Icc.mpr ⟨T.min'_le _ hR,by omega⟩
      calc T.card ≤ (Finset.Icc t (t+k)).card := Finset.card_le_card hcont
           _ = k+1 := by simp;omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
  have hc := Finset.card_le_card hsub
  have hi := Finset.card_insert_le n (T.image (fun t ↦ 2^t))
  have hm := Finset.card_image_le (s := T) (f := fun t ↦ 2^t)
  omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Set E} {F : E → ℝ}

/-- Angularly close witnesses satisfy the lag-ratio bound with the separate
bin and tracking exponents used in the manuscript. -/
theorem DirectionWitness.dyadic_ratio_sharp {Fstar η level z u : ℝ} {j J a p : ℕ} {x₀ y Y g G : E}
    (h : DirectionWitness H F Fstar η level z u (160*u*32^a) j x₀ y g)
    (H' : DirectionWitness H F Fstar η level z u (160*u*32^a) J x₀ Y G)
    (hη : 0<η) (hj : 0<j) (hz : 0<z) (hu : 1≤u) (hub : u≤z*2^p)
    (hangle : ‖supportDirection G-supportDirection g‖≤z^2/(200000*u*(160*u*32^a))) :
    J≤2^(80+6*p+10*a)*j := by
  have hu' : 0<u := by linarith
  have hp : (1:ℝ)≤32^a := one_le_pow₀ (by norm_num)
  have hu2 : 1≤u^2 := one_le_pow₀ hu
  have h1 := h.scale_ratio H' hη hj hz hu' (by positivity) hangle
  have hcap : 2+194688*u^2+4992*u*(160*u*32^a) ≤ 1000000*u^2*32^a := by
    nlinarith only [hu2,le_mul_of_one_le_right (sq_nonneg u) hp]
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap (show 0≤40000*u by positivity))
    (sqrt_nonneg j)
  have hpow := pow_le_pow_left₀ hu'.le hub 3
  rw [mul_pow,← pow_mul] at hpow
  have h₃ := mul_le_mul_of_nonneg_right hpow (show 0≤(32:ℝ)^a*sqrt j by positivity)
  have hratio : sqrt J≤(40000000000:ℝ)*2^(p*3)*32^a*sqrt j := by
    apply le_of_mul_le_mul_left (a := z^3) _ (pow_pos hz 3)
    nlinarith only [h1,h₂,h₃]
  have hbound : (40000000000:ℝ)*2^(p*3)*32^a ≤ 2^(40+p*3+5*a) := by
    rw [show (32:ℝ)=2^(5:ℕ) by norm_num,← pow_mul]
    calc _ ≤ (2:ℝ)^40*2^(p*3)*2^(5*a) := by gcongr;norm_num
         _ = 2^(40+p*3+5*a) := by rw [pow_add,pow_add]
  have H₂ := pow_le_pow_left₀ (sqrt_nonneg (J:ℝ))
    (hratio.trans (mul_le_mul_of_nonneg_right hbound (sqrt_nonneg _))) 2
  rw [sq_sqrt (Nat.cast_nonneg J),mul_pow,sq_sqrt (Nat.cast_nonneg j),← pow_mul,
    show (40+p*3+5*a)*2=80+6*p+10*a by omega] at H₂
  exact_mod_cast H₂

theorem DirectionWitness.dyadic_ratio {Fstar η level z u : ℝ} {j J a p : ℕ} {x₀ y Y g G : E}
    (h : DirectionWitness H F Fstar η level z u (160*u*32^a) j x₀ y g)
    (H' : DirectionWitness H F Fstar η level z u (160*u*32^a) J x₀ Y G)
    (hη : 0<η) (hj : 0<j) (hz : 0<z) (hu : 1≤u) (hub : u≤z*2^p)
    (hangle : ‖supportDirection G-supportDirection g‖≤z^2/(200000*u*(160*u*32^a))) :
    J≤2^(80+10*(a+p))*j :=
  (h.dyadic_ratio_sharp H' hη hj hz hu hub hangle).trans
    (Nat.mul_le_mul_right j (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Uniform pointwise count of every lag possessing a directional witness
at the given bin p and tracking scale a. The dependence on the horizon n
has disappeared. -/
theorem directional_lag_count [FiniteDimensional ℝ E] {Fstar η level z u : ℝ} {n a p : ℕ}
    (hη : 0<η) (hz : 0<z) (hu : 1≤u) (hub : u≤z*2^p) (s : Finset ℕ)
    (hs : s⊆visitGroups n) (hj : ∀ j∈s,0<j) (x₀ : E) (y g : ℕ → E)
    (hw : ∀ j∈s, DirectionWitness H F Fstar η level z u (160*u*32^a) j x₀ (y j) (g j)) :
    s.card≤2^(100*(finrank ℝ E+1)*(1+a+p)) := by
  classical
  let S := 160*u*32^a
  let r := z^2/(400000*u*S)
  let e := fun j ↦ supportDirection (g j)
  let d := finrank ℝ E
  have hu' : 0<u := by linarith
  have hS : 0<S := by dsimp [S];positivity
  have hr : 0<r := by dsimp [r];positivity
  obtain ⟨t,_,hcard,hcover⟩ := finite_direction_cover (s.image e) hr (fun c hc ↦ by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
    exact (hw j hj).direction_unit.le)
  let cell := fun c ↦ s.filter (fun j ↦ ‖e j-c‖≤r)
  have hsub : s⊆t.biUnion cell := by
    intro j hj
    obtain ⟨c,hc,hclose⟩ := hcover (e j) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    exact Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_filter.mpr ⟨hj,hclose⟩⟩
  have hcc c : (cell c).card ≤ 80+10*(a+p)+2 := by
    apply visit_group_card_of_ratio (cell c) ((Finset.filter_subset ..).trans hs)
    intro j hjc J hJc
    obtain ⟨hj',hjdist⟩ := Finset.mem_filter.mp hjc
    obtain ⟨hJ',hJdist⟩ := Finset.mem_filter.mp hJc
    apply (hw j hj').dyadic_ratio (hw J hJ') hη (hj j hj') hz hu hub
    have h := norm_sub_le_norm_sub_add_norm_sub (e J) c (e j)
    rw [norm_sub_rev c (e j)] at h
    have hangle : ‖e J-e j‖≤r+r := h.trans (add_le_add hJdist hjdist)
    refine hangle.trans_eq ?_
    change z^2/(400000*u*S)+z^2/(400000*u*S)=z^2/(200000*u*S)
    ring
  have hC : s.card≤t.card*(80+10*(a+p)+2) := by
    calc s.card ≤ (t.biUnion cell).card := Finset.card_le_card hsub
         _ ≤ ∑ c ∈ t, (cell c).card := Finset.card_biUnion_le
         _ ≤ ∑ _c ∈ t, (80+10*(a+p)+2) := Finset.sum_le_sum (fun c _ ↦ hcc c)
         _ = _ := by simp
  have hpA : (1:ℝ) ≤ 32^a := one_le_pow₀ (by norm_num)
  have hpP : (1:ℝ) ≤ 2^(p*2) := one_le_pow₀ (by norm_num)
  have hn₀ := pow_le_pow_left₀ hu'.le hub 2
  rw [mul_pow,← pow_mul] at hn₀
  have hden : 2/r ≤ 128000000*2^(p*2)*(32:ℝ)^a := by
    dsimp [r,S]
    field_simp [hz.ne']
    nlinarith only [hn₀]
  have hbase : 1+2/r≤(2:ℝ)^(29+5*(a+p)) := by
    have hpA' : (32:ℝ)^a=2^(5*a) := by rw [show (32:ℝ)=2^(5:ℕ) by norm_num,pow_mul]
    calc _ ≤ (2:ℝ)^29*2^(p*2)*32^a := by
            nlinarith only [hden,one_le_mul_of_one_le_of_one_le hpP hpA]
         _ = 2^(29+p*2+5*a) := by rw [hpA',pow_add,pow_add]
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht' := hcard.trans (pow_le_pow_left₀ (by positivity) hbase d)
  rw [← pow_mul] at ht'
  have ht'' : t.card ≤ 2^((29+5*(a+p))*d) := by exact_mod_cast ht'
  have hfactor : 80+10*(a+p)+2 ≤ 2^(7+(a+p)) := by
    have hh : a+p < 2^(a+p) := Nat.lt_two_pow_self
    rw [pow_add];norm_num;omega
  refine hC.trans ((Nat.mul_le_mul ht'' hfactor).trans ?_)
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change (29+5*(a+p))*d+(7+(a+p))≤100*(d+1)*(1+a+p)
  nlinarith

end LastIterate
