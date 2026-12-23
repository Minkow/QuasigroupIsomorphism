import Quasigroup.WordView

/-!
# Actual spaces phrased solely in terms of words

A table carries representatives of its own values. There is no global
addition on short-word classes. All comparisons in the definitions of
inclusion, generation and price use the original word equality test.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words
open Entropy
universe u
variable {A V U : Type u} {s r p : ℕ} {R : Rules A s} [AddCommGroup V] [AddCommGroup U]

structure Table (R : Rules A s) (V : Type u) [AddCommGroup V] (r : ℕ) where
  rep : V → Multiset A
  short : ∀ v, (rep v).card ≤ r
  zero : R.same (rep 0) 0
  plus : ∀ x y, R.same (rep (x+y)) (rep x + rep y)
  unique : ∀ x y, R.same (rep x) (rep y) → x = y

namespace Table
variable (T : Table R V r)

def Inside (D : Table R U r) := ∀ v, ∃ u, R.same (T.rep v) (D.rep u)

def Matches (a b : A) (v : V) := R.same {a} ({b} + T.rep v)

def block (a : A) := {b | ∃ v, T.Matches a b v}

def atoms : Set V := {v | ∃ a b, T.Matches a b v}

def Generated := AddSubgroup.closure T.atoms = ⊤

variable [Fintype A] [Nonempty A]

def price :=
  2*(Law.uniform A).ent T.block + Window.logOrder V - Real.logb 2 (Fintype.card A)

def Minimum := ∀ (U : Type u) [AddCommGroup U] [Finite U] (D : Table R U r),
  T.price ≤ D.price

def Greatest := T.Minimum ∧ ∀ (U : Type u) [AddCommGroup U] [Finite U] (D : Table R U r),
  D.Minimum → D.Inside T
end Table

namespace Alphabet

theorem form_add (x y : Multiset A) :
    form (p := p) (x+y) = form x + form y := by
  simp only [form,Multiset.map_add,Multiset.sum_add]

theorem form_letter (p : ℕ) (a : A) : form (p := p) {a} = unit p a := by simp [form]

variable (F : Alphabet R p) [Fintype A] [Fact p.Prime]

def realize (T : Table R V r) (hr : 2*r ≤ s) : F.window.Space V r where
  rep v := form (T.rep v)
  short v := (F.length_form _).trans (T.short v)
  zero := by
    have h := (F.faithful ((T.short 0).trans (by omega)) (show (0 : Multiset A).card ≤ s
      from by simp)).mpr T.zero
    simpa only [form,Multiset.map_zero,Multiset.sum_zero] using h
  plus x y := by
    have b : (T.rep x+T.rep y).card ≤ s := by
      rw [Multiset.card_add]
      have := T.short x
      have := T.short y
      omega
    rw [← form_add]
    exact (F.faithful ((T.short _).trans (by omega)) b).mpr (T.plus _ _)
  unique := by
    intro x y e
    exact T.unique _ _ ((F.faithful ((T.short _).trans (by omega))
      ((T.short _).trans (by omega))).mp e)

def output (S : F.window.Space V r) (hr : 2*r ≤ s) : Table R V r where
  rep v := F.encode (S.rep v)
  short v := S.short v
  zero := by
    have h := (F.same_read ((S.short _).trans (by omega))
      (show (F.encode 0).card ≤ s by simp [F.encode_zero])).mp S.zero
    rwa [F.encode_zero] at h
  plus x y := by
    have hx := S.short x
    have hy := S.short y
    have h : (F.encode (S.rep x)).card + (F.encode (S.rep y)).card ≤ s :=
      (Nat.add_le_add hx hy).trans (by omega)
    have h₁ := (S.short (x+y)).trans (show r ≤ s by omega)
    have h₂ := (F.plus _ _).trans h
    exact R.trans h₁ h₂ (by rw [Multiset.card_add]; exact h)
      ((F.same_read h₁ h₂).mp (S.plus x y)) (F.combine _ _ h)
  unique := fun _ _ e => S.unique ((F.same_read ((S.short _).trans (by omega))
      ((S.short _).trans (by omega))).mpr e)

theorem realizes_output (S : F.window.Space V r) (hr : 2*r ≤ s) :
    (F.realize (F.output S hr) hr).code = S.code := by
  apply S.same_code
  intro v
  have hs : (F.encode (S.rep v)).card ≤ s := (S.short v).trans (by omega)
  exact (F.same_read ((F.length_form _).trans hs) hs).mpr (F.representation _ hs)

theorem inside (T : Table R V r) (D : Table R U r) (hr : 2*r ≤ s) :
    T.Inside D ↔ (F.realize T hr).code ⊆ (F.realize D hr).code := by
  constructor
  · rintro h _ ⟨v,rfl⟩
    obtain ⟨u,e⟩ := h v
    exact ⟨u,((F.faithful ((T.short _).trans (by omega))
      ((D.short _).trans (by omega))).mpr e).symm⟩
  · intro h v
    obtain ⟨u,e⟩ := h (Set.mem_range_self v)
    exact ⟨u,(F.faithful ((T.short _).trans (by omega))
      ((D.short _).trans (by omega))).mp (Eq.symm e)⟩

theorem matching (T : Table R V r) (hr : 2*r ≤ s) (cap : 2+r ≤ s)
    (a b : A) (v : V) :
    T.Matches a b v ↔ (F.realize T hr).Match (unit p a) (unit p b) v := by
  have hi : ({a} : Multiset A).card ≤ s := by simp; omega
  have hj : ({b} + T.rep v).card ≤ s := by
    rw [Multiset.card_add,Multiset.card_singleton]
    have := T.short v
    omega
  rw [Table.Matches,← F.faithful hi hj,form_add,form_letter,form_letter]
  rfl

theorem generated (T : Table R V r) (hr : 2*r ≤ s) (room : 4*r ≤ s) (hs : 4 ≤ s) :
    T.Generated ↔ (F.realize T hr).Generated (unit p) := by
  have he : T.atoms = (F.realize T hr).atoms (unit p) := by
    ext v
    apply exists_congr
    intro a
    apply exists_congr
    intro b
    have he (i : A) : F.window.size (unit p i) = 1 := F.weight_unit i
    have h : F.window.radius = s/2 := rfl
    exact (F.matching T hr (by omega) a b v).trans
      ((F.realize T hr).match_diff (by rw [he,h]; omega) (by rw [he,he,h]; omega)
        (by rw [h]; omega))
  rw [Table.Generated,Window.Space.Generated,he]

theorem blocks (T : Table R V r) (hr : 2*r ≤ s) (room : 4*r ≤ s) (hs : 4 ≤ s)
    (a b : A) : T.block a = T.block b ↔
      (F.realize T hr).label (unit p a) = (F.realize T hr).label (unit p b) := by
  let S := F.realize T hr
  have ht (i j : A) : j ∈ T.block i ↔ S.label (unit p i) = S.label (unit p j) := by
    have he (k : A) : F.window.size (unit p k) = 1 := F.weight_unit k
    have h : F.window.radius = s/2 := rfl
    rw [S.same_iff (by rw [he,h]; omega) (by rw [he,h]; omega) (by rw [h]; omega)]
    exact exists_congr (F.matching T hr (by omega) _ _)
  constructor
  · intro e
    exact (ht a b).mp (by rw [e]; exact (ht b b).mpr rfl)
  · intro e
    ext i
    exact (ht _ _).trans ((show S.label (unit p a) = S.label (unit p i) ↔
      S.label (unit p b) = S.label (unit p i) from by rw [show S.label _ = S.label _ from e]).trans
        (ht _ _).symm)

variable [Nonempty A]

theorem price (T : Table R V r) (hr : 2*r ≤ s) (room : 4*r ≤ s) (hs : 4 ≤ s) :
    T.price = (F.realize T hr).objective (unit p) := by
  have e : (Law.uniform A).ent T.block =
      (Law.uniform A).ent ((F.realize T hr).label ∘ unit p) :=
    (Law.uniform A).change (F.blocks T hr room hs)
  rw [Table.price,e]
  rfl

end Alphabet
end QIso.Words
