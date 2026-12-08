module
public import LastIterate.Refined.SelectedGeometry
/-! Count first hits, not just starting dates. One small-variation
interval serves only its own level; all remaining hits force genuine
positive increments in the sum of all recorded envelopes. -/
@[expose] public section
namespace LastIterate.Refined
open Set Finset
private theorem level_hit_strict {m : ℕ} {L h : ℝ} {τ : Fin m → ℕ} {V : ℕ → ℝ}
    (hh : 2<h) (ht : Monotone τ)
    (hv : ∀ i,V (τ i)∈Icc (2*L+(i.val+1:ℝ)*h) (2*L+(i.val+1:ℝ)*h+2)) :
    StrictMono τ := by
  intro i j hij
  apply lt_of_le_of_ne (ht hij.le)
  intro he
  have h₁ := (hv i).2; rw [he] at h₁
  have hg : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from hij)
  linarith only [h₁,(hv j).1,mul_le_mul_of_nonneg_right hg (by linarith : 0≤h),hh]

private theorem charge_one {m : ℕ} {L h α E Δ : ℝ} {τ : Fin m → ℕ} {V : ℕ → ℝ}
    {s c : ℕ} (hα : 0<α) (hα' : α≤1) (hh : 0<h) (hspace : 2+α*h<h)
    (ht : StrictMono τ)
    (hv : ∀ i,V (τ i)∈Icc (2*L+(i.val+1:ℝ)*h) (2*L+(i.val+1:ℝ)*h+2))
    (hs : ∃ i,τ i=s) (hE : 0≤E) (hΔ : Δ≤α*h/4+E)
    (hx : ∀ i, s≤τ i → τ i≤c → |V (τ i)-V s|≤Δ) :
    let T := univ.filter (fun i ↦ s≤τ i ∧ τ i≤c)
    α*h*T.card≤(if Δ≤α*h then α*h else 0)+5*E := by
  classical
  intro T; obtain ⟨i,hi⟩ := hs
  have h₀ := mul_pos hα hh
  have base (j : Fin m) (hj : j∈T) : i≤j ∧ ((j.val:ℝ)-i.val)*h≤2+Δ := by
    have hj' := (mem_filter.mp hj).2
    have hh' := hx j hj'.1 hj'.2
    rw [← hi] at hh'
    refine ⟨ht.le_iff_le.mp (hi ▸ hj'.1),?_⟩
    linarith only [(hv j).1,(hv i).2,(abs_le.mp hh').2]
  by_cases low : Δ≤α*h
  · simp only [low,↓reduceIte]
    have hsingle : T⊆{i} := by
      intro j hj; apply mem_singleton.mpr
      have hb := base j hj
      by_contra hne
      have hlt := lt_of_le_of_ne hb.1 (Ne.symm hne)
      have hnat : (i.val:ℝ)+1≤j.val := by exact_mod_cast (show i.val+1≤j.val from hlt)
      nlinarith only [hb.2,low,hspace,mul_le_mul_of_nonneg_right hnat hh.le]
    have hcard : (T.card:ℝ)≤1 := by exact_mod_cast ((Finset.card_le_card hsingle).trans_eq (Finset.card_singleton i))
    linarith only [mul_le_mul_of_nonneg_left hcard h₀.le,hE]
  · simp only [low,↓reduceIte,zero_add]
    by_cases hnon : T.Nonempty
    · let j := T.max' hnon
      have hb := base j (T.max'_mem hnon)
      have right : i.val≤j.val := hb.1
      have hcount : T.card≤j.val-i.val+1 := by
        have hc := card_le_card_of_injOn (s:=T) (t:=range (j.val-i.val+1))
          (fun k : Fin m ↦ k.val-i.val) (fun k hk ↦ by
            have hw : k.val≤j.val := T.le_max' k hk
            apply Finset.mem_range.mpr; change k.val-i.val<j.val-i.val+1; omega)
          (fun k hk k' hk' he ↦ by
            have ha : i.val≤k.val := (base k hk).1
            have hb' : i.val≤k'.val := (base k' hk').1
            apply Fin.ext; change k.val-i.val=k'.val-i.val at he;omega)
        simpa only [card_range] using hc
      have hreal : (T.card:ℝ)≤(j.val:ℝ)-i.val+1 := by
        have hc : (T.card:ℝ)≤((j.val-i.val+1:ℕ):ℝ) := by exact_mod_cast hcount
        simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_sub right] using hc
      have ww : (T.card:ℝ)*h≤h+2+Δ := by
        linarith only [mul_le_mul_of_nonneg_right hreal hh.le,hb.2]
      have bound : (T.card:ℝ)*h≤2*h+α*h/4+E := by linarith only [ww,hΔ,hspace,h₀]
      have hgain : 3*(α*h)/4≤E := by linarith only [lt_of_not_ge low,hΔ]
      nlinarith only [mul_le_mul_of_nonneg_left bound hα.le,
        mul_le_mul_of_nonneg_right hα' h₀.le,mul_le_mul_of_nonneg_right hα' hE,hgain,hE]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hnon];simp;linarith

theorem level_charge {d : ℕ} (hd : 0<d) {L h α : ℝ} (hL : 0<L)
    (he : h=L/((20*d:ℕ)+1)) (hα : 0<α) (hα' : α≤1/8) (hspace : 2+α*h<h)
    (τ : Fin (20*d) → ℕ) (V : ℕ → ℝ) (ht : Monotone τ)
    (hv : ∀ i,V (τ i)∈Icc (2*L+(i.val+1:ℝ)*h) (2*L+(i.val+1:ℝ)*h+2))
    (S : Finset ℕ) (close : ℕ → ℕ) (E Δ : ℕ → ℝ)
    (hstart : ∀ s∈S, ∃ i,τ i=s) (hcover : ∀ i,∃ s∈S,s≤τ i ∧ τ i≤close s)
    (hE : ∀ s∈S,0≤E s ∧ Δ s≤α*h/4+E s)
    (hx : ∀ i s,s∈S → s≤τ i → τ i≤close s → |V (τ i)-V s|≤Δ s)
    (hlow : (S.filter (fun s ↦ Δ s≤α*h)).card≤4*d) :
    α*L/10≤∑ s∈S,E s := by
  classical
  have hh : 0<h := he ▸ (by positivity)
  have h₀ := mul_pos hα hh
  have hs := level_hit_strict (by linarith only [hspace,h₀]) ht hv
  let cells (s : ℕ) := univ.filter (fun i ↦ s≤τ i ∧ τ i≤close s)
  have hsum : 20*d≤∑ s∈S,(cells s).card := by
    have sub : (univ : Finset (Fin (20*d)))⊆S.biUnion cells := by
      intro i _;obtain ⟨s,hs,h,h'⟩ := hcover i
      exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨mem_univ _,h,h'⟩⟩
    simpa only [card_univ,Fintype.card_fin] using (Finset.card_le_card sub).trans card_biUnion_le
  have hub := sum_le_sum (s:=S) fun s hs' ↦ charge_one hα (by linarith) hh hspace hs hv (hstart s hs')
    (hE s hs').1 (hE s hs').2 (fun i ↦ hx i s hs')
  change (∑ s∈S,(α*h)*(cells s).card)≤∑ s∈S,((if Δ s≤α*h then α*h else 0)+5*E s) at hub
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_filter] at hub
  simp only [sum_const,nsmul_eq_mul] at hub
  have hlow' : ((S.filter (fun s ↦ Δ s≤α*h)).card:ℝ)≤4*(d:ℝ) := by exact_mod_cast hlow
  have hsum' : 20*(d:ℝ)≤∑ s∈S,((cells s).card:ℝ) := by exact_mod_cast hsum
  have hd' : (1:ℝ)≤d := by exact_mod_cast hd
  have hη : h*(20*(d:ℝ)+1)=L := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (eq_div_iff (by positivity)).mp he
  nlinarith only [hub,mul_le_mul_of_nonneg_left hsum' h₀.le,mul_le_mul_of_nonneg_right hlow' h₀.le,
    mul_le_mul_of_nonneg_right hd' h₀.le,congrArg (fun x : ℝ ↦ α*x) hη,h₀]
end LastIterate.Refined
