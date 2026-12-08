module
public import LastIterate.Refined.MainAssembly
public import LastIterate.Refined.StochasticTail

/-! Supply the numerical budgets of the actual stopped recursion,
including the predecessor-indexed bank, all recorded energy and the
summed probability of panel failures. -/
@[expose] public section
namespace LastIterate.Refined
open Set Real MeasureTheory Signs Panel Cross Refinement LastIterate.Localization
universe u v
theorem configured_rate : ConfiguredSupplier.{u,v} := by
  intro Q c Cp C γ U R B α b M hp hQ hc hCp hPC hγ hγ' hsample hB hα hα' hb hM
    Ω Z _ _ d n H μ _ loss P _ η seed W samples x₀ run p hη hH hclosed hdiam hd hn L room
  let u₀ := U*refineLog d
  let h := refineSpacing L d
  let z := b*h/sqrt u₀
  let r := refineRow R U d-1
  obtain ⟨hu,hnr,hr,rbound,hspan,hfail⟩ := hsample.room d hd
  have hrow : r+1=refineRow R U d := Nat.sub_add_cancel hnr
  rw [← hrow] at hr hspan hfail
  obtain ⟨htall,hzmin,hzL,hsep,hvar,hcap,hprior,hMu,hcost,hangle,henergy,_⟩ := room.room
  have hL : 1≤L := by nlinarith only [htall,sq_nonneg (2/(η*sqrt n))]
  have hL' := zero_lt_one.trans_le hL
  have he : h=L/((20*d:ℕ)+1) := by simp only [h,refineSpacing,Nat.cast_mul,Nat.cast_ofNat]
  have hh : 0<h := he ▸ (by positivity)
  have hu₀ : 0≤u₀ := (by norm_num : (0:ℝ)≤2).trans hu
  let a := 4*(exp 1*4380000)
  have ha : 1≤a := by dsimp [a];linarith only [one_le_exp (by norm_num : (0:ℝ)≤1)]
  have hA : 2*(4*(8*(exp 1*4380000)))^2≤M :=
    (le_max_left ..).trans ((le_max_right ..).trans hM)
  have hA' : 16*a^2≤M := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hM))
  have hR : 10*radiusEnergy B/α≤M := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hM))
  have hsA : (a*sqrt u₀)^2=a^2*u₀ := by rw [mul_pow,sq_sqrt hu₀]
  have hsize : 8*(a*sqrt u₀)^2≤h := by
    rw [hsA]
    change M*u₀≤α*h/12 at hMu
    nlinarith only [mul_le_mul_of_nonneg_right hA' hu₀,hMu,
      mul_le_mul_of_nonneg_right hα' hh.le,mul_nonneg (sq_nonneg a) hu₀,hh.le]
  have hge : 1≤a*sqrt u₀ := one_le_mul_of_one_le_of_one_le ha (one_le_sqrt.mpr ((by norm_num : (1:ℝ)≤2).trans hu))
  have hang : 2/L+16*(a*sqrt u₀)^2/h≤1/(4*sqrt d) := by
    rw [hsA]; apply le_trans _ hangle
    exact add_le_add (le_refl _) (div_le_div_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_right hA' hu₀] : 16*(a^2*u₀)≤M*u₀) hh.le)
  have hK : 0≤dimPenalty d := div_nonneg (sq_nonneg _) (zero_le_one.trans (refine_log hd).1)
  have henergy' : radiusEnergy B*dimPenalty d/(α*L/10)≤1/100 := by
    apply le_trans _ henergy
    rw [show radiusEnergy B*dimPenalty d/(α*L/10)=(10*radiusEnergy B/α)*dimPenalty d/L by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR hK) hL'.le
  have hfail' : refineFailure Q (r+1) u₀ c Cp ≤ refineFailure Q (r+1) u₀ c C := by
    unfold refineFailure
    gcongr
  have hbud : ((20*d:ℕ):ℝ)*refineFailure Q (r+1) u₀ c Cp ≤ 1/10000 := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    let m := 20*(d:ℝ)
    change m*_≤_
    apply (mul_le_mul_of_nonneg_left (hfail'.trans hfail) (by dsimp [m];positivity : 0≤m)).trans
    change m*(1/(100000*(m+1)))≤1/10000
    rw [←mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by dsimp [m];positivity)).mpr
    dsimp [m];linarith only [Nat.cast_nonneg d (α:=ℝ)]
  have hΓ : 0≤α*h+u₀ := add_nonneg (mul_nonneg hα.le hh.le) hu₀
  have hrow' : Cp*((d:ℝ)+(20*d:ℕ)+2)≤(r+1:ℕ) := by
    push_cast at hr ⊢
    apply le_trans _ hr; gcongr
  change 2+α*h+h/8+C*u₀≤h at hprior
  have ht := stochastic_tail run p hη hH hclosed hdiam hd hn hp hCp.le hγ' hQ hL he hα hα' hB hu hzmin hzL htall
    hrow' hspan hcost ((mul_le_mul_of_nonneg_right hA hu₀).trans hMu) hsize hang hge hsep hvar
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPC hΓ) hγ.le).trans hcap)
    (by linarith only [hprior,mul_le_mul_of_nonneg_right hPC hu₀] : 2+h/8+α*h+Cp*u₀≤h)
    hbud henergy'
  apply ht.trans_eq
  unfold tailError
  have hz : z=b*L/((20*d+1)*sqrt (U*refineLog d)) := by simp only [z,h,u₀,refineSpacing,div_eq_mul_inv,mul_inv_rev];ring
  change _+(exp _+((20*d:ℕ):ℝ)*(4*exp (-(z^2/10^13)))+_)=_
  rw [hz,Nat.cast_mul,Nat.cast_ofNat];ring
end LastIterate.Refined
