module
public import LastIterate.Averages
public import LastIterate.Lower.SmallStep
public import LastIterate.History
import all LastIterate.Lower.SmallStep
import all LastIterate.Averages

/-! Common public affine experiment for the two new confidence-independent
lower bounds. The sample space is the *whole* interval [-1,1], so the
deterministic small slope and the two-sign law change only mu. -/
public section
namespace LastIterate.ConfidenceScalar
open Set MeasureTheory ProbabilityTheory Real
open scoped BigOperators

abbrev Obs := Icc (-1:ℝ) 1
def minus : Obs := ⟨-1,by constructor <;> norm_num⟩
def plus : Obs := ⟨1,by constructor <;> norm_num⟩
def zeroObs : Obs := ⟨0,by constructor <;> norm_num⟩
def loss (G w : ℝ) (z : Obs) : ℝ := G*(z:ℝ)*w

noncomputable def atSlope (a G : ℝ) (ha : 0≤a) (hG : 0<G) (haG : a≤G) : Obs :=
  ⟨a/G,⟨by linarith [div_nonneg ha hG.le],(div_le_one hG).mpr haG⟩⟩

noncomputable def biased : Measure Obs :=
  ENNReal.ofReal (3/4:ℝ) • Measure.dirac plus +
    ENNReal.ofReal (1/4:ℝ) • Measure.dirac minus

instance : IsProbabilityMeasure biased where
  measure_univ := by
    simp only [biased,add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

theorem plus_ne_minus : plus≠minus := by
  intro h
  have := congrArg Subtype.val h
  norm_num [plus,minus] at this

theorem biased_minus : biased {minus}=ENNReal.ofReal (1/4:ℝ) := by
  simp [biased,Measure.dirac_apply' _ (measurableSet_singleton _),plus_ne_minus]

theorem affine_data {H : Set ℝ} (hH : Convex ℝ H) (h0 : (0:ℝ)∈H)
    (μ : Measure Obs) [IsProbabilityMeasure μ] {G : ℝ} (hG : 0≤G) :
    PopulationLossOn H μ (loss G) G := by
  refine ⟨?_,?_,?_,⟨0,h0,?_⟩⟩
  · exact (measurable_const.mul (measurable_subtype_coe.comp measurable_snd)).mul
      (measurable_subtype_coe.comp measurable_fst)
  · intro z
    refine ⟨hH,?_⟩
    intro x _ y _ a b _ _ _
    simp only [loss,smul_eq_mul]
    exact le_of_eq (by ring)
  · intro x _ y _ z
    rw [show loss G x z-loss G y z=(G*(z:ℝ))*(x-y) by unfold loss;ring,
      abs_mul,abs_mul,abs_of_nonneg hG,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hG (abs_le.mpr z.2)) (abs_nonneg _)
  · change Integrable (fun z : Obs ↦ G*(z:ℝ)*0) μ
    simp

theorem slope_risk (a G : ℝ) (ha : 0≤a) (hG : 0<G) (haG : a≤G) (w : ℝ) :
    populationRisk (Measure.dirac (atSlope a G ha hG haG)) (loss G) w=a*w := by
  rw [populationRisk,integral_dirac]
  dsimp [loss,atSlope]
  field_simp

theorem biased_risk (G w : ℝ) : populationRisk biased (loss G) w=G*w/2 := by
  rw [populationRisk,biased,integral_add_measure]
  · simp only [integral_smul_measure,integral_dirac,loss,plus,minus,smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤3/4),
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/4)]
    ring
  all_goals exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem slope_min {H : Set ℝ} (_h0 : (0:ℝ)∈H) (hw : ∀ w∈H,0≤w)
    (a G : ℝ) (ha : 0≤a) (hG : 0<G) (haG : a≤G) :
    IsMinOn (populationRisk (Measure.dirac (atSlope a G ha hG haG)) (loss G)) H 0 := by
  apply isMinOn_iff.mpr;intro w hmem
  rw [slope_risk,slope_risk,mul_zero]
  exact mul_nonneg ha (hw w hmem)

theorem biased_min {H : Set ℝ} (_h0 : (0:ℝ)∈H) (hw : ∀ w∈H,0≤w) {G : ℝ} (hG : 0≤G) :
    IsMinOn (populationRisk biased (loss G)) H 0 := by
  apply isMinOn_iff.mpr;intro w hmem
  rw [biased_risk,biased_risk,mul_zero,zero_div]
  exact div_nonneg (mul_nonneg hG (hw w hmem)) (by norm_num)

theorem slope_excess {H : Set ℝ} (h0 : (0:ℝ)∈H) (hw : ∀ w∈H,0≤w)
    (a G : ℝ) (ha : 0≤a) (hG : 0<G) (haG : a≤G) (w : ℝ) :
    excessRisk H (Measure.dirac (atSlope a G ha hG haG)) (loss G) w=a*w := by
  rw [excessRisk,optimalRisk_eq_of_min h0 (slope_min h0 hw a G ha hG haG),slope_risk,slope_risk,mul_zero,sub_zero]

theorem biased_excess {H : Set ℝ} (h0 : (0:ℝ)∈H) (hw : ∀ w∈H,0≤w)
    {G : ℝ} (hG : 0≤G) (w : ℝ) :
    excessRisk H biased (loss G) w=G*w/2 := by
  rw [excessRisk,optimalRisk_eq_of_min h0 (biased_min h0 hw hG),biased_risk,biased_risk,mul_zero,zero_div,sub_zero]

abbrev Sample (n : ℕ) := Fin n → Obs
noncomputable abbrev iid (μ : Measure Obs) (n : ℕ) := Measure.pi (fun _ : Fin n ↦ μ)

def read {n : ℕ} (s : Sample n) (i : ℕ) : Obs := if h : i<n then s ⟨i,h⟩ else zeroObs

theorem read_in_range {n : ℕ} (s : Sample n) (i : Fin n) :
    read s i.val=s i := by simp [read,i.isLt]

theorem read_measurable {n : ℕ} (i : ℕ) : Measurable (fun s : Sample n ↦ read s i) := by
  by_cases hi : i<n
  · simp only [read,hi,↓reduceDIte];exact measurable_pi_apply _
  · simp only [read,hi,↓reduceDIte];exact measurable_const

def blockIndices (n s k : ℕ) (hk : s+k≤n) : Finset (Fin n) :=
  Finset.univ.map ⟨fun j : Fin k ↦ ⟨s+j.val,by omega⟩,
    fun i j h ↦ Fin.ext (by have := congrArg Fin.val h;dsimp at this;omega)⟩

def adverseBlock (n s k : ℕ) (hk : s+k≤n) : Set (Sample n) :=
  ⋂ i ∈ blockIndices n s k hk, (fun w : Sample n ↦ w i) ⁻¹' {minus}

theorem adverse_measurable (n s k : ℕ) (hk : s+k≤n) : MeasurableSet (adverseBlock n s k hk) :=
  (blockIndices n s k hk).measurableSet_biInter
    (fun i _ ↦ measurable_pi_apply i (measurableSet_singleton _))

theorem adverse_read {n s k : ℕ} {hk : s+k≤n} {w : Sample n}
    (hw : w∈adverseBlock n s k hk) (i : ℕ) (hi : i<k) : read w (s+i)=minus := by
  have h := mem_iInter₂.mp hw (⟨s+i,by omega⟩:Fin n) (Finset.mem_map.mpr ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩)
  simpa only [read,show s+i<n by omega,↓reduceDIte,mem_preimage,mem_singleton_iff] using h

theorem adverse_probability (n s k : ℕ) (hk : s+k≤n) :
    (iid biased n).real (adverseBlock n s k hk)=(1/4:ℝ)^k := by
  have hi : iIndepFun (fun j (w : Sample n) ↦ w j) (iid biased n) :=
    iIndepFun_pi (X:=fun _ : Fin n ↦ id) (fun _ ↦ aemeasurable_id)
  have hsingle (i : Fin n) :
      (iid biased n) ((fun w : Sample n ↦ w i) ⁻¹' {minus})=ENNReal.ofReal (1/4:ℝ) := by
    rw [←Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),
      (measurePreserving_eval (fun _ : Fin n ↦ biased) i).map_eq,biased_minus]
  rw [measureReal_def,adverseBlock,hi.measure_inter_preimage_eq_mul _ (fun _ _ ↦ measurableSet_singleton minus)]
  simp [hsingle,blockIndices]

section Seed
variable {U : Type*} [MeasurableSpace U] (ν : Measure U) [IsProbabilityMeasure ν]
variable {n : ℕ}

omit [IsProbabilityMeasure ν] in
theorem seed_event (μ : Measure Obs) [IsProbabilityMeasure μ] (B : Set U) (hB : MeasurableSet B) :
    (ν.prod (iid μ n)).real (Prod.fst ⁻¹' B)=ν.real B :=
  measurePreserving_fst.measureReal_preimage hB.nullMeasurableSet

omit [IsProbabilityMeasure ν] in
theorem seeded_adverse (B : Set U) (s k : ℕ) (hk : s+k≤n) :
    (ν.prod (iid biased n)).real (B ×ˢ adverseBlock n s k hk)=ν.real B*(1/4:ℝ)^k := by
  rw [measureReal_prod_prod,adverse_probability]

theorem deterministic_observations (q : Obs) :
    ∀ᵐ w ∂ν.prod (iid (Measure.dirac q) n),∀ i<n,read w.2 i=q := by
  have h (i : Fin n) : ∀ᵐ w ∂ν.prod (iid (Measure.dirac q) n),w.2 i=q :=
    ((measurePreserving_eval (fun _ : Fin n ↦ Measure.dirac q) i).comp
      (measurePreserving_snd (μ:=ν))).quasiMeasurePreserving.ae
        (show ∀ᵐ x ∂Measure.dirac q,x=q by simp)
  filter_upwards [ae_all_iff.mpr h] with w hw i hi
  simpa only [read,hi,↓reduceDIte] using hw ⟨i,hi⟩
end Seed

/-- General deterministic slow slope bound from the simultaneous one-step
inequality on the half-line. The step can later be evaluated on the seed. -/
theorem slow_ray_path {n : ℕ} {a D G η : ℝ} {W : ℕ→ℝ}
    (hw : ∀ i≤n,W i∈SmallStep.ray) (h0 : W 0=D)
    (hs : HasSteps SmallStep.ray W (fun _ v ↦ a*v) η G n) :
    ∀ i≤n,D-i*(η*a)≤W i := by
  intro i
  induction i with
  | zero => intro _; simp [h0]
  | succ i ih =>
    intro hi
    have h := SmallStep.ray_force (hw i (by omega)) (hs i (by omega))
    rw [Nat.cast_succ]
    linarith only [h,ih (by omega)]

theorem negative_ray_prefix {n k : ℕ} {D G η : ℝ} {W : ℕ→ℝ} {z : ℕ→Obs}
    (hη : 0≤η) (hG : 0≤G) (hw : ∀ i≤n,W i∈SmallStep.ray) (h0 : W 0=D)
    (hs : HasSteps SmallStep.ray W (fun i v ↦ loss G v (z i)) η G n)
    (hk : k≤n) (hz : ∀ i<k,z i=minus) :
    W k=D+k*(η*G) := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hfirst := ih (by omega) (fun i hi ↦ hz i (by omega))
    have hi : k<n := by omega
    have hforce : W k+η*G≤W (k+1) := by
      have hstep := hs k hi
      have hlin : ∀ u∈SmallStep.ray,
          2*η*((-G)*W k-(-G)*u)≤‖W k-u‖^2-‖W (k+1)-u‖^2+η^2*G^2 := by
        intro u hu
        simpa only [loss,hz k (by omega),minus,mul_neg_one] using hstep u hu
      have h := SmallStep.ray_force (hw k hi.le) hlin
      linarith only [h]
    have hm := hs.motion hη hG hi (hw k hi.le)
    rw [Real.norm_eq_abs] at hm
    have hy := (abs_le.mp hm).2
    rw [Nat.cast_succ]
    linarith only [hforce,hy,hfirst]

theorem sum_natCast (n : ℕ) :
    (∑ i∈Finset.range n,(i:ℝ))=(n:ℝ)*((n:ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ];ring

theorem average_ge {n : ℕ} (hn : 0<n) {W : ℕ→ℝ} {a : ℝ}
    (h : ∀ i<n,a≤W i) : a ≤ iterateAverage n W := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hsum := Finset.sum_le_sum (s:=Finset.range n) (f:=fun _ ↦ a)
    (g:=W) (fun i hi ↦ h i (Finset.mem_range.mp hi))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
  change a ≤ (n:ℝ)⁻¹*∑ i∈Finset.range n,W i
  rw [←div_eq_inv_mul,le_div_iff₀ hn',mul_comm]
  exact hsum

theorem arithmetic_average {n : ℕ} (hn : 0<n) {W : ℕ→ℝ} (D a : ℝ)
    (h : ∀ i<n,W i=D+i*a) : iterateAverage n W=D+((n:ℝ)-1)*a/2 := by
  unfold LastIterate.iterateAverage
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i hi ↦ h i (Finset.mem_range.mp hi)),
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.sum_mul,sum_natCast]
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp

end LastIterate.ConfidenceScalar

