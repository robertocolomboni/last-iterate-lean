module
public import LastIterate.Signs.Rademacher
/-! The improved Poincare inequality for even functions of independent
fair signs. A two-parity induction diagonalizes a single sign at a time;
no external sharp Khintchine constant is an axiom. -/
@[expose] public section
namespace LastIterate.Signs.Cube
open scoped BigOperators
abbrev Vertex (n : ℕ) := Fin n → Bool
abbrev Observable (n : ℕ) := Vertex n → ℝ
variable {n : ℕ}
noncomputable def mean (f : Observable n) := 𝔼 σ,f σ
def side (f : Observable (n+1)) (b : Bool) : Observable n := fun t ↦ f (Fin.cons b t)
noncomputable def plus (f g : Observable n) : Observable n := fun t ↦ (f t+g t)/2
noncomputable def minus (f g : Observable n) : Observable n := fun t ↦ (f t-g t)/2
noncomputable def sq (f : Observable n) : Observable n := fun t ↦ (f t)^2
theorem mean_succ (f : Observable (n+1)) : mean f=mean (plus (side f true) (side f false)) := by
  let e : Vertex (n+1) ≃ Vertex n × Bool :=
    (Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)).symm.trans (Equiv.prodComm _ _)
  have he : mean f=𝔼 u : Vertex n × Bool,f (e.symm u) := by
    exact Fintype.expect_equiv e _ _ (fun _ ↦ by simp)
  rw [he,←Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_congr rfl;intro s _
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp [e,side,plus]
theorem mean_add (f g : Observable n) : mean (fun s ↦ f s+g s)=mean f+mean g :=
  Finset.expect_add_distrib ..
theorem mean_le {f g : Observable n} (h : ∀ s,f s≤g s) : mean f≤mean g :=
  Finset.expect_le_expect (fun s _ ↦ h s)
theorem mean_nonneg {f : Observable n} (h : ∀ s,0≤f s) : 0≤mean f :=
  Finset.expect_nonneg (fun s _ ↦ h s)
theorem mean_const (x : ℝ) : mean (fun _ : Vertex n ↦ x)=x := Fintype.expect_const _
theorem mean_half_add (f g : Observable n) : mean (plus f g)=(mean f+mean g)/2 := by
  have eq : plus f g=fun s ↦ (1/2:ℝ)*(f s+g s) := by funext s;dsimp [plus];ring
  rw [eq,mean,←Finset.mul_expect,Finset.expect_add_distrib];dsimp [mean];ring
theorem mean_succ_sq (f : Observable (n+1)) :
    mean (sq f)=mean (sq (plus (side f true) (side f false)))+
      mean (sq (minus (side f true) (side f false))) := by
  rw [mean_succ,←mean_add];congr 1;funext s;dsimp [sq,plus,minus,side];ring

noncomputable def energy : {n : ℕ} → Observable n → ℝ
  | 0,_ => 0
  | _+1,f => (energy (side f true)+energy (side f false))/2+
      mean (sq (minus (side f true) (side f false)))
theorem energy_nonneg (f : Observable n) : 0≤energy f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change 0≤(_+_)/2+_
    exact add_nonneg (div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)) (mean_nonneg fun _ ↦ sq_nonneg _)
theorem energy_split (f g : Observable n) :
    energy (plus f g)+energy (minus f g)=(energy f+energy g)/2 := by
  induction n with
  | zero => simp [energy]
  | succ n ih =>
    let df := minus (side f true) (side f false)
    let dg := minus (side g true) (side g false)
    have h : mean (sq (minus (side (plus f g) true) (side (plus f g) false)))+
        mean (sq (minus (side (minus f g) true) (side (minus f g) false)))=(mean (sq df)+mean (sq dg))/2 := by
      rw [←mean_add,←mean_half_add];congr 1;funext s;dsimp [df,dg,minus,plus,side,sq];ring
    have ht := ih (side f true) (side g true)
    have hf := ih (side f false) (side g false)
    change energy (side (plus f g) true)+energy (side (minus f g) true)=_ at ht
    change energy (side (plus f g) false)+energy (side (minus f g) false)=_ at hf
    simp only [energy];dsimp only [df,dg] at h
    linarith only [h,ht,hf]

def flip (s : Vertex n) : Vertex n := fun i ↦ !(s i)
def Even (f : Observable n) := ∀ s,f (flip s)=f s
def Odd (f : Observable n) := ∀ s,f (flip s)= -f s
theorem flip_cons (b : Bool) (s : Vertex n) : flip (Fin.cons b s)=Fin.cons (!b) (flip s) := by
  funext i;refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [flip]
theorem parity_energy (f : Observable n) :
    (Even f → 2*(mean (sq f)-(mean f)^2)≤energy f) ∧
    (Odd f → mean f=0 ∧ mean (sq f)≤energy f) := by
  induction n with
  | zero =>
    let s : Vertex 0 := fun i ↦ Fin.elim0 i
    have es (g : Observable 0) : mean g=g s := by
      have e : g=fun _ ↦ g s := funext fun t ↦ congrArg g (Subsingleton.elim t s)
      rw [e,mean_const]
    have ef : flip s=s := Subsingleton.elim .. 
    simp only [es,energy,sq,sub_self,mul_zero,le_refl]
    refine ⟨fun _ ↦ trivial,?_⟩;intro ho;have hh := ho s;rw [ef] at hh
    have hz : f s=0 := by linarith only [hh]
    simp [hz]
  | succ n ih =>
    let a := plus (side f true) (side f false)
    let b := minus (side f true) (side f false)
    have em : mean f=mean a := mean_succ _
    have eq : mean (sq f)=mean (sq a)+mean (sq b) := mean_succ_sq _
    have ee : energy f=energy a+energy b+mean (sq b) := by
      rw [show energy a+energy b=_ from energy_split (side f true) (side f false)]
      rfl
    constructor
    · intro he
      have swap (j : Bool) (s : Vertex n) : side f (!j) (flip s)=side f j s := by
        simpa only [side,flip_cons] using he (Fin.cons j s)
      have ha : Even a := fun s ↦ by dsimp [a,plus];rw [←swap false s,←swap true s];simp;ring
      have hb : Odd b := fun s ↦ by dsimp [b,minus];have h₁:=swap false s;have h₂:=swap true s;simp only [Bool.not_false,Bool.not_true] at *;rw [h₁,h₂];ring
      rw [em,eq,ee];linarith only [(ih a).1 ha,((ih b).2 hb).2]
    · intro ho
      have swap (j : Bool) (s : Vertex n) : side f (!j) (flip s)= -side f j s := by
        simpa only [side,flip_cons] using ho (Fin.cons j s)
      have ha : Odd a := fun s ↦ by dsimp [a,plus];have h₁:=swap false s;have h₂:=swap true s;simp only [Bool.not_false,Bool.not_true] at *;rw [h₁,h₂];ring
      obtain ⟨hm,hs⟩ := (ih a).2 ha
      rw [em,eq,ee];exact ⟨hm,by linarith only [hs,energy_nonneg b]⟩
end LastIterate.Signs.Cube
