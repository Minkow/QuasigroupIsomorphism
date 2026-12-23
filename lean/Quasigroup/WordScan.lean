import Quasigroup.WordCover
import Quasigroup.WindowEnumeration

/-! A scan of at most (N+1)^r words for short representatives and
exact integer comparisons of local scores. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso
open Entropy

namespace Words.Alphabet
variable {A : Type*} {s p r : ℕ} {R : Rules A s}

def letter (p : ℕ) : Option A → Form A p
  | none => 0
  | some a => unit p a

def spelling (p : ℕ) (v : Fin r → Option A) := ∑ i, letter p (v i)

theorem spells (p : ℕ) (w : Multiset A) (fit : w.card ≤ r) :
    ∃ v : Fin r → Option A, spelling p v = form w := by
  induction r generalizing w with
  | zero =>
    have h : w = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨fun _ => none,by simp [spelling,h,form]⟩
  | succ k ih =>
    cases w using Multiset.induction_on with
    | empty => exact ⟨fun _ => none,by simp [spelling,letter,form]⟩
    | @cons a w =>
      rw [Multiset.card_cons] at fit
      obtain ⟨v,hv⟩ := ih w (by omega)
      refine ⟨Fin.cons (some a) v,?_⟩
      rw [spelling,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,letter]
      exact (congrArg (unit p a + ·) hv).trans (by simp [form])

variable [Fact p.Prime] [Fintype A] (F : Alphabet R p)

theorem spelling_short (v : Fin r → Option A) : F.window.size (spelling p v) ≤ r := by
  have h (x : Option A) : F.window.size (letter p x) ≤ 1 := by
    cases x with
    | none => rw [letter,F.window.zero]; omega
    | some a => exact (F.weight_unit a).le
  simpa only [card_univ,Fintype.card_fin,mul_one] using
    F.window.uniform_sum univ (fun i => letter p (v i)) (fun i _ => h _)

theorem scan (hr : r ≤ s) : F.window.shortValues r =
    Set.range (fun v : Fin r → Option A => F.window.view (spelling p v)) := by
  ext a
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (F.encode x).card ≤ r at hx
    obtain ⟨v,hv⟩ := spells p _ hx
    refine ⟨v,?_⟩
    dsimp only
    rw [hv]
    exact (F.same_read ((F.length_form _).trans (hx.trans hr)) (hx.trans hr)).mpr
      (F.representation _ (hx.trans hr))
  · rintro ⟨v,rfl⟩
    exact ⟨_,F.spelling_short v,rfl⟩

theorem scan_size (hr : r ≤ s) :
    (F.window.shortValues r).ncard ≤ (Fintype.card A + 1)^r := by
  rw [F.scan hr]
  let f := fun v : Fin r → Option A => F.window.view (spelling p v)
  have h := Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  rw [Nat.card_eq_fintype_card (α := Fin r → Option A),Fintype.card_fun,Fintype.card_fin, Fintype.card_option] at h
  exact h

end Words.Alphabet

namespace Entropy.Window
variable {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [AddCommGroup G]
    {W : Window G} {X : Ω → G} {r : ℕ} {C D : Set G}

def partition (W : Window G) (X : Ω → G) (C : Set G) :=
  Setoid.ker (W.blockOf X C)

theorem price_count (W : Window G) (X : Ω → G) (C : Set G) :
    W.price X C = Entropy.score (W.partition X C) C.ncard := by
  unfold price Entropy.score partition Law.ent
  have he : (Law.uniform Ω).p = Entropy.uniform := by
    funext i; simp [Law.uniform,Entropy.uniform]
  rw [he]

theorem compare (X : Ω → G) (hc : W.length r C) (hd : W.length r D) :
    W.price X C ≤ W.price X D ↔
      C.ncard^(Fintype.card Ω) * denom (W.partition X D) ≤
      D.ncard^(Fintype.card Ω) * denom (W.partition X C) := by
  rw [price_count,price_count]
  exact Entropy.compare _ _ _ _ hc.order_pos hd.order_pos

omit [Nonempty Ω] in
theorem denom_bound (W : Window G) (X : Ω → G) (C : Set G) :
    denom (W.partition X C) ≤ (Fintype.card Ω)^(2*Fintype.card Ω) := by
  unfold denom
  have h (i : Ω) : Entropy.count (W.partition X C) i ≤ Fintype.card Ω :=
    Finset.card_le_univ _
  refine le_trans (prod_le_prod' (s := (univ : Finset Ω)) (fun i _ => Nat.pow_le_pow_left (h i) 2)) ?_
  rw [prod_const,card_univ,← pow_mul]

end Entropy.Window
end QIso
