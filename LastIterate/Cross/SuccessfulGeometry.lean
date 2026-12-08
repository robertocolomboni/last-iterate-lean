module

public import LastIterate.Cross.FromLocal

/-! Convert all local conclusions on a successful path into the
exact low-risk, feasible hull and all-directions hypotheses of the
six-level cone contradiction. -/

public section
namespace LastIterate.Cross
open Set Real MeasureTheory Signs Panel Panel.Commit
open scoped RealInnerProductSpace

theorem impossible_local_panels {d r : ℕ} (hd : 0<d) {H : Set (RowVector d)}
    {F : RowVector d → ℝ} (hF : ConvexOn ℝ H F) (hlip : LipschitzOnWith 1 F H)
    {Fstar η h L B v C γ u : ℝ} (hη : 0<η) (hL : 0<L) (hh : 0<h) (hB : 1≤B) (hsize : 8*B^2≤h)
    (room : 2/L+16*B^2/h≤1/(4*sqrt d)) (hsep : 2+h/8≤L/2) (hvar : 2+v+h/8≤h/2)
    (hcap : C*(v+u)/γ≤h/8) (hγ : γ≤1) (hprior : 2+h/8+v+C*u≤h)
    (x : H) (hx : Fstar+η*(4*L)<F x)
    (level V : Fin (6*d) → ℝ) (hlvl : ∀ i,level i≤3*L) (hgap : ∀ i j,i<j → level i+h≤level j)
    (hV : ∀ i,V i∈Icc (level i) (level i+2))
    (R : Fin (6*d) → Fin (r+1) → RowVector d) (rep : ℕ → RowVector d)
    (q : Fin (6*d) → RowVector d) (J : Fin (6*d) → ℕ)
    (hq : ∀ i,q i∈H ∧ 0<J i ∧ level i-v≤(F (q i)-Fstar)/η ∧
      supportSlope H F (q i)≤B/sqrt (J i) ∧ ‖(x:RowVector d)-q i‖≤B*η*sqrt (J i))
    (hrep : ∀ i : Fin (6*d),rep i.val∈convexHull ℝ (range (R i)))
    (hcert : ∀ (i : Fin (6*d)) (hi : i.val+1<6*d),
      Certifies H F (q ⟨i.val+1,hi⟩,R i,fun k : Fin i.val ↦ rep k.val) (rep i.val))
    (K : Fin (6*d) → Fin (r+1) → ℕ) (a : Fin (6*d) → Fin (r+1) → H) (w : (i : Fin (6*d)) → Fin i.val → H)
    (hw : ∀ i j,(w i j:RowVector d)=rep j.val)
    (hloc : ∀ i,LocalConclusions F η γ C v u (Fstar+η*V i) x (K i) (w i) (a i))
    (hrow : ∀ i,(∃ b,F (a i b)≤Fstar+η*V i+η*(h/8)) →
      range (R i)={y | ∃ b,F (a i b)≤Fstar+η*V i+η*(h/8) ∧ (a i b:RowVector d)=y}) : False := by
  have heq i := hrow i (local_exists_candidate hη hγ hcap (hloc i))
  have hlow i b : R i b∈H ∧ F (R i b)≤Fstar+η*(level i+2+h/8) := by
    have hR := mem_range_self (f := R i) b
    rw [heq] at hR
    obtain ⟨j,hf,he⟩ := hR
    rw [← he]
    exact ⟨(a i j).2,hf.trans (by
      have hmax := mul_le_mul_of_nonneg_left (hV i).2 hη.le
      linarith only [hmax])⟩
  apply impossible_committed_rows hd hF hlip hη hL hh hB hsize room hsep hvar x x.2 hx R rep level hlvl hgap hlow q J hq hrep hcert
  intro i y hy
  have hold (k : Fin i.val) : F (w i k)≤Fstar+η*V i-η*(v+C*u) := by
    let j : Fin (6*d) := ⟨k.val,k.2.trans i.2⟩
    have hR := risk_hull (U := range (R j)) hF (fun _ ⟨b,he⟩ ↦ he ▸ hlow j b) _ (hrep j)
    change F (w i k : RowVector d)≤_
    rw [hw]
    have hg := hgap j i k.2
    have hb : level j+2+h/8≤V i-(v+C*u) := by linarith only [hg,(hV i).1,hprior]
    exact hR.2.trans (by linarith only [mul_le_mul_of_nonneg_left hb hη.le])
  have hsame : (fun k ↦ (w i k:RowVector d))=(fun k : Fin i.val ↦ rep k.val) := funext (hw i)
  rw [← hsame] at hy
  obtain ⟨b,hf,hch⟩ := local_hull_chord hη hcap (hloc i) hold y hy
  have hmem : (a i b:RowVector d)∈range (R i) := by rw [heq];exact ⟨b,hf,rfl⟩
  obtain ⟨j,he⟩ := hmem
  exact ⟨j,he ▸ hch⟩

end LastIterate.Cross

