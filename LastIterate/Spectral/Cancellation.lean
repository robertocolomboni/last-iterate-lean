module
public import LastIterate.Spectral.Split
/-! Cancel the conditional severity at the intermediate lag using every
negative signed term in the first segment, and the preliminary estimate
at its own entry history on the remaining segment. -/
public section
namespace LastIterate.Spectral
open Real Set Finset MeasureTheory Filter ProbabilityTheory Refinement
open scoped BigOperators Classical
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
theorem tower_linear (G : Filtration ℕ mΩ) {s t : ℕ} (hst : s≤t) {A B X : Ω → ℝ}
    (iB : Integrable B P) (iA : Integrable A P) (c e : ℝ)
    (hb : ∀ᵐ w ∂P,P[X|G t] w≤B w+c*A w+e) :
    ∀ᵐ w ∂P,P[X|G s] w≤P[B|G s] w+c*P[A|G s] w+e := by
  let E : Ω → ℝ := fun _ ↦ e
  let R := B+c • A
  have iR : Integrable R P := iB.add (iA.smul c)
  have hmon := condExp_mono (m:=G s) integrable_condExp (iR.add (integrable_const e)) (g:=R+E) hb
  filter_upwards [hmon,condExp_condExp_of_le (μ:=P) (f:=X) (G.mono hst) (G.le t),
    condExp_add iR (integrable_const e) (G s),condExp_add iB (iA.smul c) (G s),
    condExp_smul (μ:=P) c A (G s)] with w he htop h₁ h₂ h₃
  change P[P[X|G t]|G s] w≤P[R+E|G s] w at he
  change P[R+E|G s] w=(P[R|G s]+P[E|G s]) w at h₁
  change P[R|G s] w=_ at h₂
  simpa only [htop,h₁,h₂,h₃,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show P[E|G s]=E from condExp_const (G.le s) e] using he

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {d n : ℕ} {H : Set (Euc d)}
    {loss : Euc d → Z → ℝ} {η : ℝ} {seed : InitialInformation Ω} {W : ℕ → Ω → H} {z : ℕ → Ω → Z} {x₀ : H}
theorem fixed_from_transfer (run : FiniteSampleRun P μ H loss η 1 n x₀ seed W z) (p : PopulationLossOn H μ loss 1)
    (o : ProxObjective H (populationRisk μ loss)) (hη : 0<η) (hd : 0<d)
    (transfer : ∀ (s v j : ℕ),0<j → j≤v → s+(v-j)≤n →
      ∀ᵐ w ∂P,P[severity o η W (s+(v-j)) j|run.filtration s] w≤transferC*(1+severity o η W s v w))
    {s h l : ℕ} (hh : 0<h) (hl : 0<l) (hn : s+h≤n) :
    let k := h+l
    ∀ᵐ w ∂P,P[value o η W (s+h) l | run.filtration s] w-value o η W s k w≤
      η*cutConstant*profile d (log ((k:ℝ)/l)) := by
  intro k
  let F := run.filtration
  let V := value o η W
  let A := severity o η W
  let T := log ((k:ℝ)/l)
  let g := profile d T
  have hk : k=h+l := rfl
  have hd' : 0<(d:ℝ) := Nat.cast_pos.mpr hd
  have hl' : 0<(l:ℝ) := Nat.cast_pos.mpr hl
  by_cases hlong : 4*exp splitB*l≤(k:ℝ)
  · let j := splitIndex k
    let b := k-j
    let t := s+b
    let H₀ := harm j b
    obtain ⟨hlj,hjk,hB,hB',hT⟩ := split_geometry hl hlong
    change 2*l≤j at hlj;change j<k at hjk
    change splitB≤H₀ at hB;change H₀≤splitB+3 at hB'
    have hj : 0<j := by omega
    have ht : t≤n := by dsimp [t,b];omega
    have hb : b<k := by dsimp [b];omega
    have e₁ : k-b=j := by dsimp [b];omega
    have e₂ : t+(j-l)=s+h := by dsimp [t,b];omega
    have hXi := severity_integrable run p o hη ht hj
    have hprefix := signed_segment run p o hη (s:=s) (h:=b) (k:=k) hb ht
    rw [e₁] at hprefix
    let c i := η/(2*((k-i:ℕ)-1:ℝ))
    have htr i (hi : i<b) : ∀ᵐ w ∂P,P[A t j|F s] w≤transferC*(1+P[A (s+i) (k-i)|F s] w) := by
      have e : s+i+(k-i-j)=t := by dsimp [t,b] at *;omega
      have hjv : j≤k-i := by dsimp [b] at hi;omega
      have hx := transfer (s+i) (k-i) j hj hjv (e ▸ ht)
      rw [e] at hx
      have hhx := tower_linear F (Nat.le_add_right s i) (B:=0) (integrable_zero ..)
        (severity_integrable run p o hη (show s+i≤n by dsimp [t] at ht;omega) (hj.trans_le hjv))
        transferC transferC (hx.mono fun w hw ↦ hw.trans_eq (by simp only [Pi.zero_apply,zero_add];ring))
      simpa only [condExp_zero,Pi.zero_apply,zero_add,mul_add,mul_one,add_comm] using hhx
    have hcon i : ∀ᵐ w ∂P,i<b → P[A t j|F s] w≤transferC*(1+P[A (s+i) (k-i)|F s] w) := by
      by_cases hi : i<b
      · exact (htr i hi).mono fun _ he _ ↦ he
      · exact .of_forall fun _ he ↦ (hi he).elim
    let r := log ((j:ℝ)/l)
    have hr : 0≤r := log_nonneg ((one_le_div hl').mpr (by exact_mod_cast (show l≤j by omega)))
    have hrT : r≤T := log_le_log (div_pos (Nat.cast_pos.mpr hj) hl') (div_le_div_of_nonneg_right (Nat.cast_le.mpr hjk.le) hl'.le)
    have hprof := profile_mono hd' hr hrT
    have hpre := preliminary run p o hη hd (s:=t) (h:=j-l) (l:=l) (by omega) hl (e₂ ▸ hn)
    rw [Nat.sub_add_cancel (show l≤j by omega),e₂] at hpre
    have hrem := tower_linear F (show s≤t from Nat.le_add_right ..) (value_integrable run p o hη ht hj) hXi
      (η*preConstant) (η*preConstant*(1+g)) (hpre.mono fun w hw ↦ by
        have hu := mul_le_mul_of_nonneg_left hprof (mul_nonneg hη.le (by linarith only [pre_constant_parts.2.2.2] : 0≤preConstant))
        change P[V (s+h) l|F t] w-V t j w≤η*preConstant*(1+A t j w+profile d r) at hw
        change P[V (s+h) l|F t] w≤V t j w+η*preConstant*A t j w+η*preConstant*(1+g)
        change η*preConstant*profile d r≤η*preConstant*g at hu
        linarith only [hw,hu])
    have hnA : (0:Ω → ℝ)≤ᵐ[P] P[A t j|F s] := by
      apply condExp_nonneg;exact .of_forall fun w ↦ by change 0≤severity o η W t j w;rw [severity_sq];positivity
    have hf := large_span hd hT
    have hg : 0≤g := (profile_pos_le hd' (show 0≤T by linarith only [hT])).1
    have hC : 0<transferC := by norm_num [transferC]
    filter_upwards [hprefix,ae_all_iff.mpr hcon,hrem,hnA] with w hp hall hlst ha
    let x := P[A t j|F s] w
    have hx : 0≤x := ha
    have hsum := sum_le_sum (s:=range b) (fun i hi ↦ show c i*(1-P[A (s+i) (k-i)|F s] w)≤c i*(2-x/transferC) by
      have hi' := mem_range.mp hi
      have hpos : (1:ℝ)<(k-i:ℕ) := by exact_mod_cast (show 1<k-i by dsimp [b] at hi';omega)
      apply mul_le_mul_of_nonneg_left _ (by dsimp [c];positivity)
      have ht' := hall i hi'
      have hh' : x/transferC≤1+P[A (s+i) (k-i)|F s] w := (div_le_iff₀ hC).mpr (ht'.trans_eq (mul_comm ..))
      linarith only [hh'])
    rw [←sum_mul] at hsum
    change (∑ i∈range b,c i*(1-P[A (s+i) (k-i)|F s] w))≤(∑ i∈range b,c i)*(2-x/transferC) at hsum
    have hc : (∑ i∈range b,c i)=(η/2)*H₀ := (descending_weights hb η).trans (by rw [e₁])
    rw [hc] at hsum
    have hinc := hp.trans hsum
    change P[V t j|F s] w-V s k w≤η/2*H₀*(2-x/transferC) at hinc
    change P[V (s+h) l|F s] w≤P[V t j|F s] w+η*preConstant*x+η*preConstant*(1+g) at hlst
    have hxC : preConstant*x≤H₀/2*(x/transferC) := by
      have hcoef : preConstant≤(H₀/2)/transferC := (le_div_iff₀ hC).mpr (by linarith only [splitB_spec.2,hB])
      exact (mul_le_mul_of_nonneg_right hcoef hx).trans_eq (by ring)
    have hbudget : H₀+preConstant*(1+g)≤cutConstant*g := by
      have hz : 0≤splitB+3+preConstant := by linarith only [splitB_spec.1,pre_constant_parts.2.2.2]
      have hbonus := mul_le_mul_of_nonneg_left hf hz
      change (splitB+3+preConstant)*1≤(splitB+3+preConstant)*(3*g) at hbonus
      unfold cutConstant
      nlinarith only [hB',hbonus,hg,mul_nonneg (le_trans (by norm_num) splitB_spec.1) hg]
    linarith only [hlst,hinc,mul_le_mul_of_nonneg_left hxC hη.le,mul_le_mul_of_nonneg_left hbudget hη.le]
  · have he := elementary_segment run p o hη (s:=s) (h:=h) (k:=k) (by omega) hn
    rw [show k-h=l by omega] at he
    exact he.mono fun w hh ↦ hh.trans ((mul_le_mul_of_nonneg_left (short_span hd hl (show l≤k by omega) (lt_of_not_ge hlong)) hη.le).trans_eq (mul_assoc ..).symm)
end LastIterate.Spectral
