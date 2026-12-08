module
public import LastIterate.Exact.CondatAlgebra
public import LastIterate.Exact.Envelope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Geometric realization of the normalized sum-of-squares certificate
at the actual old and new envelope minimizers. Even at the last step,
s=0, no artificial positive smoothing parameter is introduced. -/
@[expose] public section
namespace LastIterate.Exact.Condat
open Set Real Filter Refinement
open scoped RealInnerProductSpace Topology
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {H : Set E} {f : E → ℝ} {g : E → E}

structure UnitSmooth (f : E → ℝ) (g : E → E) : Prop where
  model : ∀ x y, ‖g y-g x‖^2/2≤f y-f x-⟪g x,y-x⟫ ∧ f y-f x-⟪g x,y-x⟫≤‖y-x‖^2/2

omit [ProperSpace E] in
theorem UnitSmooth.normal (hf : UnitSmooth f g) (hH : Convex ℝ H) {x u : E} (hx : x∈H)
    (hs : RelativeSupport H f x u) {v : E} (hv : v∈H) : ⟪u-g x,v-x⟫≤0 := by
  let V := v-x
  let δ (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have hz' : Tendsto (fun k ↦ δ k*(‖V‖^2/2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hz.mul_const (‖V‖^2/2)
  apply ge_of_tendsto' hz'
  intro k
  have hk : 0<δ k := by dsimp [δ]; positivity
  have hk1 : δ k≤1 := (div_le_one (by positivity : 0<(k:ℝ)+1)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) k])
  have hzH : x+δ k • V∈H := by
    rw [show x+δ k • V=(1-δ k) • x+δ k • v by dsimp [V]; module]
    exact hH hx hv (sub_nonneg.mpr hk1) hk.le (by ring)
  have hr := hs _ hzH
  have hu := (hf.model x (x+δ k • V)).2
  simp only [add_sub_cancel_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hk,mul_pow] at hr hu
  rw [inner_sub_left]
  apply (mul_le_mul_iff_of_pos_left hk).mp
  linarith only [hr,hu]

def potential (o : ProxObjective H f) (s : ℝ) (x : E) := if hs : 0<s then moreau o s hs x else f x
def residual (o : ProxObjective H f) {t : ℝ} (ht : 0<t) (x : E) := t⁻¹ • (x-o.prox t ht x)
def predictable (o : ProxObjective H f) (g : E → E) {t : ℝ} (ht : 0<t) (x : E) :=
  -(residual o ht x)-t⁻¹ • (g (o.prox t ht x)-g x)

theorem potential_formula (o : ProxObjective H f) {t : ℝ} (ht : 0<t) (x : E) :
    potential o t x=f (o.prox t ht x)+t/2*‖residual o ht x‖^2 := by
  rw [potential,dite_eq_left ht,moreau,o.proxDisplacement_eq ht,residual,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht)]
  field_simp

theorem new_envelope (o : ProxObjective H f) (hf : UnitSmooth f g) {q : E} (hq : q∈H) {s : ℝ} (hs : 0≤s) :
    ∃ u∈H, ∃ U : E,q-u=s • U ∧ potential o s q=f u+s/2*‖U‖^2 ∧ ∀ v∈H,⟪U-g u,v-u⟫≤0 := by
  rcases hs.eq_or_lt with h|h
  · rw [← h]; exact ⟨q,hq,g q,by simp,by simp [potential],by simp⟩
  · let u := o.prox s h q
    exact ⟨u,(o.prox_spec h q).1,residual o h q,by simp [u,residual,smul_smul,h.ne'],potential_formula o h q,
      fun v hv ↦ hf.normal o.convex.1 (o.prox_spec h q).1 (o.prox_support h q) hv⟩

set_option maxHeartbeats 800000 in
theorem noisy_step (o : ProxObjective H f) (hf : UnitSmooth f g) {t : ℝ} (ht : 2≤t)
    (x e : E) (hq : x-(g x+e)∈H) :
    potential o (t-2) (x-(g x+e))≤potential o t x+
      ⟪predictable o g (by linarith : 0<t) x,e⟫+‖e‖^2/(2*(t-1)) := by
  have htp : 0<t := by linarith
  let p := o.prox t htp x
  let q := x-(g x+e)
  let Gp := residual o htp x
  obtain ⟨u,hu,U,hqu,hnew,hnormal⟩ := new_envelope o hf hq (sub_nonneg.mpr ht)
  change q-u=(t-2) • U at hqu
  let a := Gp-U
  let b := g x+e-U
  let A := g p-g u
  let B := g x-g u
  have hxP : x-p=t • Gp := by simp [Gp,p,residual,smul_smul,htp.ne']
  have htU : t • U=x-(g x+e)-u+(U+U) := by
    rw [sub_smul,two_smul] at hqu
    exact (sub_eq_iff_eq_add.mp hqu.symm)
  have hpu : b-U-t • a=p-u := by
    dsimp only [a,b]; rw [smul_sub,← hxP]
    rw [htU]; abel
  have hxu : (t-1) • U+b=x-u := by
    dsimp only [b]; rw [sub_smul,one_smul,htU]; abel
  have hpx : -t • (U+a)=p-x := by rw [show U+a=Gp by dsimp [a]; abel,neg_smul,← hxP]; abel
  have hsu : B+e-b=U-g u := by dsimp only [B,b]; abel
  have hgu : U-(B+e-b)=g u := by rw [hsu]; abel
  have hgx : U+b-e=g x := by dsimp only [b]; abel
  have hA : A-B=g p-g x := by dsimp only [A,B]; abel
  have hGp : U+a=Gp := by dsimp only [a]; abel
  have hI := weighted_identity ht U a b A B e (f p) (f u) (f x)
  dsimp only at hI
  rw [hgu,hgx,hpu,hxu,hpx,← hqu,hsu,hGp] at hI
  have hres (y z : E) : 0≤smoothRes (f y) (f z) (g z) (y-z) (g y-g z) := by
    unfold smoothRes; linarith only [(hf.model z y).1]
  have hnon := weights_nonneg ht (hres p u) (hres x u) (hres p x)
    (neg_nonneg.mpr (hnormal p (o.prox_spec htp x).1)) (neg_nonneg.mpr (hnormal q hq))
  have hI' := add_nonneg hnon (squares_nonneg ht a b A B e)
  rw [hA] at hI
  change potential o (t-2) q≤_
  rw [hnew,potential_formula o htp]
  change f u+(t-2)/2*‖U‖^2≤f p+t/2*‖Gp‖^2+⟪-Gp-t⁻¹ • (g p-g x),e⟫+_
  linarith only [hI,hI']

end
end LastIterate.Exact.Condat
