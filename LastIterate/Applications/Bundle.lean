module
public import LastIterate.Applications.ClassicalSteps
/-! Finite supporting bundle with one distinguished support at the current
iterate, and any number of additional minorants of the *same* sample.
Convex minorants (not necessarily affine) suffice. -/
@[expose] public section
namespace LastIterate.Applications
open Set ClassicalSteps
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : Set E} {f : E → ℝ} {x g w : E} {η G : ℝ}
noncomputable def bundle (p : E → ℝ) (B : List (E → ℝ)) (v : E) :=
  B.foldr (fun a t ↦ max (a v) t) (p v)
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem bundle_range (p : E → ℝ) (B : List (E → ℝ)) (v : E) :
    p v≤bundle p B v ∧ (∀ a∈B,a v≤bundle p B v) ∧
      ∀ t : ℝ,p v≤t → (∀ a∈B,a v≤t) → bundle p B v≤t := by
  induction B with
  | nil => simp [bundle]
  | cons b B hi =>
    change p v≤max (b v) (bundle p B v) ∧ _ ∧ _
    refine ⟨hi.1.trans (le_max_right ..),?_,?_⟩
    · intro a ha;rcases List.mem_cons.mp ha with rfl|ha
      · exact le_max_left .. 
      · exact (hi.2.1 a ha).trans (le_max_right ..)
    · intro t ht hB; exact max_le (hB b (by simp)) (hi.2.2 t ht fun a ha ↦ hB a (List.mem_cons_of_mem _ ha))
theorem bundle_convex (hp : ConvexOn ℝ H (plane f x g)) (B : List (E → ℝ))
    (hc : ∀ a∈B,ConvexOn ℝ H a) : ConvexOn ℝ H (bundle (plane f x g) B) := by
  induction B with
  | nil => exact hp
  | cons a B hi => exact (hc a (by simp)).sup (hi (fun b hb ↦ hc b (List.mem_cons_of_mem _ hb)))
theorem bundle_model (hH : Convex ℝ H) (hx : x∈H) (hw : w∈H) (hg : ‖g‖≤G)
    (hs : RelativeSupport H f x g) (B : List (E → ℝ))
    (hc : ∀ a∈B,ConvexOn ℝ H a) (hb : ∀ a∈B,∀ v∈H,a v≤f v)
    (hm : IsMinOn (fun v ↦ bundle (plane f x g) B v+‖v-x‖^2/(2*η)) H w) :
    ProximalModelStep H η G x w (bundle (plane f x g) B) f := by
  refine ⟨hx,hw,bundle_convex (plane_convex hH) B hc,hm,sandwich hg ?_⟩
  intro v hv
  have h := bundle_range (plane f x g) B v
  exact ⟨h.1,h.2.2 _ (hs v hv) fun a ha ↦ hb a ha v hv⟩
end LastIterate.Applications
