import Quasigroup.QuadExtend

/-! Maintain the graph of a partial homomorphism. Testing the fiber over zero suffices to certify the entire graph. -/
set_option autoImplicit false
namespace QIso.Fourier.Greedy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {n : ℕ} [NeZero n]

abbrev Rows (A : Type*) (n : ℕ) := Finset (A × ZMod n)

def Single (R : Rows A n) := ∀ u ∈ R, u.1 = 0 → u.2 = 0

structure Closed (R : Rows A n) : Prop where
  zero : (0,0) ∈ R
  add : ∀ u ∈ R, ∀ v ∈ R, u+v ∈ R
  neg : ∀ u ∈ R, -u ∈ R

structure Good (R : Rows A n) : Prop extends Closed R where
  single : Single R

namespace Closed
variable {R : Rows A n} (C : Closed R)

def group : AddSubgroup (A × ZMod n) where
  carrier := ↑R
  zero_mem' := C.zero
  add_mem' := fun a b => C.add _ a _ b
  neg_mem' := C.neg _

omit [NeZero n] in
theorem size : Nat.card C.group = R.card := by
  change Nat.card ↥R = R.card
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

end Closed

namespace Good
variable {R : Rows A n} (V : Good R)

omit [NeZero n] in
include V in
theorem unique {u v : A × ZMod n} (r : u ∈ R) (s : v ∈ R) (e : u.1 = v.1) :
    u = v := by
  have h := V.single (u + -v) (V.add _ r _ (V.neg _ s)) (by simp [e])
  have k : u.2 + -v.2 = 0 := h
  exact Prod.ext e (sub_eq_zero.mp (by rwa [sub_eq_add_neg]))

omit [NeZero n] in
include V in
theorem size [Fintype A] : R.card ≤ Fintype.card A :=
  (card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    (fun _ h _ j e => V.unique h j e)).trans_eq (card_univ)

end Good

end QIso.Fourier.Greedy

