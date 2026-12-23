import Quasigroup.TranslationLayer

/-! Transport the original colorings from a full answer on the
marked positions. The correction stage makes one query per free row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {X : Type w} [AddAction A X] [MulAction G X]
  {R : Type r} [AddCommGroup R] {Z : Type s} {n : ℕ}

namespace Normalizer
variable (d : Normalizer G A X)


open Short Schreier Glue
variable {d} {N : Subgroup G}
    {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)] {φ : ∀ k, ZMod n →+ B k}

variable [NeZero n] [Finite A] [Module (ZMod n) A] [Fintype K] [Fintype X] [DecidableEq Z]
    [N.Normal] (r : d.Represents N) (split : Split φ) (code : Code (ZMod n) (Z → ℤ))
    (member : G → List G → Bool) (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (T : List N) (gen : groupOf T = ⊤) (f h : X → Z)

abbrev Remaining (d : Normalizer G A X) (φ : ∀ k, ZMod n →+ B k)
    (code : Code (ZMod n) (Z → ℤ)) (f h : X → Z) :=
  (d.rows (ZMod n)).Solver φ (pattern A code f) (pattern A code h)

def freeList (A : Type v) [AddCommGroup A] [AddAction A X] [Finite A]
    (code : Code (ZMod n) (Z → ℤ)) (f : X → Z) :=
  letI := Fintype.ofFinite (pattern A code f).Open
  (Finset.univ : Finset (pattern A code f).Open).toList

omit [Module (ZMod n) A] in
theorem listed (i : (pattern A code f).Open) : i ∈ freeList A code f := by
  simp [freeList]

theorem few : (freeList A code f).length ≤ Nat.card X := by
  letI := Fintype.ofFinite (pattern A code f).Open
  unfold freeList
  rw [Finset.length_toList,Finset.card_univ,← Nat.card_eq_fintype_card,
    ← Row.total (X := X) (A := A) (n := n)]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

def lift (solve : d.Remaining φ code f h)
    (s : State G) (valid : (reply s).Correct (fun g =>
      ∀ i, d.colors φ code f i = d.colors φ code h (g • i))) :
    {a : State G // (reply a).Correct (fun g => ∀ x, f x = h (g • x))} := by
  have cap : Nat.card (ZMod n) ≤ n := by rw [Nat.card_eq_fintype_card,ZMod.card]
  let t := Action.recover member ok (r.layer (ZMod n)) (freeList A code f) n T split gen
    (listed code f) cap solve s (fun g => (d.marked φ code f h g).symm.trans (valid g))
  exact ⟨t.val,fun g => (d.encode code f h g).symm.trans (t.property g)⟩

def reference [∀ k, Finite (B k)] : d.Remaining φ code f h :=
  Action.fallback member ok Finset.univ.toList (fun _ => by simp)

end Normalizer
end QIso.Shifts
