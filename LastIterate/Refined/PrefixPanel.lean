module
public import LastIterate.Refined.Panel

/-! Project the padded panel conclusion onto the genuine shorter older
list by zero-extending its arbitrary simplex coefficients. The empty
simplex is included, without any spurious feasibility requirement. -/
@[expose] public section
namespace LastIterate.Refined
open Set MeasureTheory ProbabilityTheory Real Panel Signs

theorem sum_prefix {M : Type*} [AddCommMonoid M] {k m : ℕ} (hkm : k≤m) (f : Fin m → M)
    (hz : ∀i : Fin m,k ≤ i.val → f i=0) : ∑ i,f i=∑ j : Fin k,f (j.castLE hkm) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [Fin.sum_univ_add]
  have h₀ : (∑ i : Fin a,f (i.natAdd k))=0 := Finset.sum_eq_zero (fun i _ ↦ hz _ (by simp))
  rw [h₀,add_zero]
  rfl

theorem local_prefix {d m k r : ℕ} (hkm : k≤m) {H : Set (RowVector d)} {F : RowVector d → ℝ}
    {η γ C v u base : ℝ} {x : H} {K : Fin r → ℕ} {w : Fin m → H} {a : Fin r → H}
    (hh : LocalConclusions F η γ C v u base x K w a) :
    LocalConclusions F η γ C v u base x K (fun j : Fin k ↦ w (j.castLE hkm)) a := by
  refine ⟨hh.1,?_⟩
  intro β hb hs
  let B (i : Fin m) := if h : i.val<k then β ⟨i.val,h⟩ else 0
  have hpos i : 0≤B i := by dsimp [B];split_ifs <;> first | exact hb _ | rfl
  have he i (hi : k ≤ i.val) : B i=0 := by simp [B,not_lt.mpr hi]
  have hx (j : Fin k) : B (j.castLE hkm)=β j := by simp [B,j.2]
  have hB : ∑ i,B i=1 := by rw [sum_prefix hkm B he];simpa only [hx] using hs
  have hF : ∑ i,B i*F (w i) = ∑ j : Fin k,β j*F (w (j.castLE hkm)) := by
    rw [sum_prefix hkm _ (fun i hi ↦ by rw [he i hi,zero_mul])]
    simp only [hx]
  have hE : ∑ i,B i • (w i:RowVector d) = ∑ j : Fin k,β j • (w (j.castLE hkm):RowVector d) := by
    rw [sum_prefix hkm _ (fun i hi ↦ by rw [he i hi,zero_smul])]
    simp only [hx]
  simpa only [hF,hE] using hh.2 B hpos hB

end LastIterate.Refined
