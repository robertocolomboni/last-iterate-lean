module
public import LastIterate.Scalar.LevelDrift
public import LastIterate.Scalar.UpperMean

/-! Integrate the level drift under the independent REALIZED sample law
and use equality of the current/next potentials under stationarity. -/
@[expose] public section
namespace LastIterate.Scalar
open Set MeasureTheory
variable {a b η G : ℝ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {loss : ℝ → Z → ℝ} {L : Z → ℝ}

noncomputable def levelEnergy (v x : Ivl a b) := (max ((x:ℝ)-v) 0)^2
theorem continuous_levelEnergy (v : Ivl a b) : Continuous (levelEnergy v) :=
  ((continuous_subtype_val.sub continuous_const).max continuous_const).pow 2

namespace MomentLoss
variable (l : MomentLoss a b μ loss L)
include l

theorem level_sample_mean (hη : 0<η) (hG : ∀ z,L z≤G) (u v x : Ivl a b) (huv : u≤v) (hux : u≤x) :
    (if v≤x then 2*η*(populationRisk μ loss x-populationRisk μ loss v) else 0) ≤
    levelEnergy v x - (∫ z,levelEnergy v (l.map η u x z) ∂μ) +
      (if (v:ℝ)-η*G≤x then 5*(η*G)^2 else 0) := by
  let c := if (v:ℝ)-η*G≤x then 5*(η*G)^2 else 0
  obtain ⟨C,hC⟩ := compact_bound (continuous_levelEnergy v)
  have hi : Integrable (fun z ↦ levelEnergy v (l.map η u x z)) μ :=
    test_int ((l.map_measurable η u).comp (measurable_const.prodMk measurable_id)) (continuous_levelEnergy v).measurable hC
  have hd : Integrable (fun z ↦ levelEnergy v x-levelEnergy v (l.map η u x z)) μ := (integrable_const _).sub hi
  have he : (∫ z,levelEnergy v x-levelEnergy v (l.map η u x z)+c ∂μ) =
      levelEnergy v x-(∫ z,levelEnergy v (l.map η u x z) ∂μ)+c := by
    rw [integral_add hd (integrable_const c),integral_sub (integrable_const _) hi]; simp
  change _ ≤ _-_+c
  rw [← he]
  by_cases h : v≤x
  · simp only [h,↓reduceIte,populationRisk]
    rw [← integral_sub (l.integrable x) (l.integrable v),← integral_const_mul]
    apply integral_mono (((l.integrable x).sub (l.integrable v)).const_mul _) (hd.add (integrable_const c))
    intro z
    have hh := l.level_drift hη u v x huv hux z (hG z)
    simp only [h,↓reduceIte] at hh
    exact hh
  · simp only [h,↓reduceIte]
    apply integral_nonneg; intro z
    have hh := l.level_drift hη u v x huv hux z (hG z)
    simp only [h,↓reduceIte] at hh
    exact hh

theorem stationary_integral_drift (hη : 0<η) (hG : ∀ z,L z≤G)
    (u v : Ivl a b) (huv : u≤v) (π : Measure (Ivl a b)) [IsProbabilityMeasure π]
    (hf : ∀ᵐ x ∂π,u≤x) (hπ : (π.prod μ).map (fun q ↦ l.map η u q.1 q.2)=π) :
    2*η*(∫ x,(if v≤x then populationRisk μ loss x-populationRisk μ loss v else 0) ∂π) ≤
    5*(η*G)^2*π.real {x | (v:ℝ)-η*G≤(x:ℝ)} := by
  let e := levelEnergy v
  let A := {x : Ivl a b | (v:ℝ)-η*G≤(x:ℝ)}
  have ha : MeasurableSet A := measurableSet_le measurable_const measurable_subtype_coe
  let d (x : Ivl a b) := populationRisk μ loss x-populationRisk μ loss v
  have hc : Continuous d := l.risk_lipschitz.continuous.sub continuous_const
  obtain ⟨D,hD⟩ := compact_bound hc
  have hd : Integrable ((Ici v).indicator d) π := (test_int measurable_id hc.measurable hD).indicator measurableSet_Ici
  let c := 5*(η*G)^2
  have hA : Integrable (A.indicator (fun _ ↦ c)) π := (integrable_const c).indicator ha
  obtain ⟨C,hC⟩ := compact_bound (continuous_levelEnergy v)
  have he : Integrable e π := test_int measurable_id (continuous_levelEnergy v).measurable hC
  have he' : Integrable (fun q : Ivl a b × Z ↦ e (l.map η u q.1 q.2)) (π.prod μ) :=
    test_int (l.map_measurable η u) (continuous_levelEnergy v).measurable hC
  have hi : Integrable (fun x ↦ ∫ z,e (l.map η u x z) ∂μ) π := he'.integral_prod_left
  have heq : (∫ x,∫ z,e (l.map η u x z) ∂μ ∂π) = ∫ x,e x ∂π := by
    calc _ = ∫ q,e (l.map η u q.1 q.2) ∂π.prod μ := (integral_prod _ he').symm
         _ = ∫ x,e x ∂(π.prod μ).map (fun q ↦ l.map η u q.1 q.2) :=
           (integral_map (l.map_measurable η u).aemeasurable (continuous_levelEnergy v).aestronglyMeasurable).symm
         _ = _ := by rw [hπ]
  have hib : Integrable (fun x ↦ e x-(∫ z,e (l.map η u x z) ∂μ)) π := he.sub hi
  have hh := integral_mono_ae (hd.const_mul (2*η)) (hib.add hA) (hf.mono fun x hx ↦ by
    have hs := l.level_sample_mean hη hG u v x huv hx
    by_cases hv : v≤x <;> simpa only [Pi.add_apply,Ici,Set.indicator,mem_ofPred_eq,A,hv,↓reduceIte,
      mul_zero,d,c,e] using hs)
  change (∫ x,2*η*((Ici v).indicator d x) ∂π) ≤ ∫ x,e x-(∫ z,e (l.map η u x z) ∂μ)+A.indicator (fun _ ↦ c) x ∂π at hh
  rw [integral_const_mul,integral_add hib hA,integral_sub he hi,heq,sub_self,zero_add,
    integral_indicator_const _ ha,smul_eq_mul,mul_comm (π.real A) c] at hh
  exact hh

end MomentLoss
end LastIterate.Scalar
