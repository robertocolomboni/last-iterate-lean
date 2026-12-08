module
public import LastIterate.Exact.Relabel

/-! Reduction of the open dimension-free exact-prox expectation question,
in both directions. Neither rate is asserted without the other. -/
@[expose] public section
namespace LastIterate.Exact
open Real
noncomputable section

def CanonicalRate (C : ℝ) := ∀ {d n : ℕ} (_ : 0<d) (hn : 0<n) {D G η : ℝ},
  0<D → 0<G → 0<η → η=D/(G*sqrt n) → ∀ X : ExactCase d hn D G η,X.value≤C*(D*G/sqrt n)
def FullRate (C : ℝ) := ∀ {d n : ℕ} (_ : 0<d) (hn : 0<n) {D G η : ℝ},
  0<D → 0<G → 0<η → ∀ X : ExactCase d hn D G η,X.value≤C*(min (D*G) (D^2/(n*η))+η*G^2)

theorem full_of_canonical {C : ℝ} (hc : 0<C) (h : CanonicalRate C) : FullRate (C+2) := by
  intro d n hd hn D G η hD hG hη X
  let r := sqrt (n:ℝ)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr : 0<r := sqrt_pos.mpr hn'
  have hr2 : r*r=n := mul_self_sqrt hn'.le
  have hG2 := mul_pos hη (sq_pos_of_pos hG)
  have hDG := mul_pos hD hG
  have hl := div_pos (sq_pos_of_pos hD) (mul_pos hn' hη)
  have hm := lt_min hDG hl
  by_cases hs : (n:ℝ)*η*G≤D
  · have he : D*G≤D^2/(n*η) := (le_div_iff₀ (mul_pos hn' hη)).mpr (by
      linarith only [mul_le_mul_of_nonneg_left hs hD.le])
    rw [min_eq_left he]
    have hx := X.cap hη hG.le
    nlinarith only [hx,mul_le_mul_of_nonneg_right hs hG.le,hG2,mul_nonneg hc.le (add_nonneg hDG.le hG2.le)]
  by_cases hb : D/(G*r)≤η
  · let D' := η*G*r
    have hD' : D≤D' := by linarith only [(div_le_iff₀ (mul_pos hG hr)).mp hb]
    have he : η=D'/(G*r) := by dsimp [D']; field_simp
    have hv := h hd hn (hD.trans_le hD') hG hη he (X.large hD' le_rfl)
    rw [X.value_large,show D'*G/sqrt n=η*G^2 by change (η*G*r)*G/r=_; field_simp] at hv
    nlinarith only [hv,hm,hG2,mul_nonneg hc.le hm.le]
  · let G' := D/(η*r)
    have hG' : G≤G' := (le_div_iff₀ (mul_pos hη hr)).mpr (by
      linarith only [(lt_div_iff₀ (mul_pos hG hr)).mp (lt_of_not_ge hb)])
    have he : η=D/(G'*sqrt n) := by change η=D/(D/(η*r)*r); field_simp
    have hv := h hd hn hD (hG.trans_le hG') hη he (X.large le_rfl hG')
    have hv' : D*G'/sqrt n=D^2/(n*η) := by
      change D*(D/(η*r))/r=_
      field_simp
      nlinarith only [hr2]
    rw [X.value_large,hv'] at hv
    have hsmall : D^2/(n*η)≤D*G := (div_le_iff₀ (mul_pos hn' hη)).mpr (by
      linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hs) hD.le])
    rw [min_eq_right hsmall]
    nlinarith only [hv,hl,hG2,mul_nonneg hc.le hG2.le]

theorem canonical_of_full {C : ℝ} (hc : 0<C) (h : FullRate C) : CanonicalRate (2*C) := by
  intro d n hd hn D G η hD hG hη heta X
  let r := sqrt (n:ℝ)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr : 0<r := sqrt_pos.mpr hn'
  have hr2 : r*r=n := mul_self_sqrt hn'.le
  have hv := h hd hn hD hG hη X
  have h₂ : η*G^2=D*G/r := by rw [heta]; change D/(G*r)*G^2=_; field_simp
  have h₁ : D^2/(n*η)=D*G/r := by
    rw [heta]; change D^2/(n*(D/(G*r)))=_
    field_simp
    nlinarith only [hr2]
  rw [h₂,h₁] at hv
  change _≤2*C*(D*G/r)
  linarith only [hv,mul_le_mul_of_nonneg_left (min_le_right (D*G) (D*G/r)) hc.le]

theorem prox_canonical : (∃ C : ℝ,0<C ∧ CanonicalRate C) ↔ ∃ C' : ℝ,0<C' ∧ FullRate C' := by
  constructor
  · rintro ⟨C,hc,h⟩; exact ⟨C+2,by linarith,full_of_canonical hc h⟩
  · rintro ⟨C,hc,h⟩; exact ⟨2*C,by positivity,canonical_of_full hc h⟩

end
end LastIterate.Exact
