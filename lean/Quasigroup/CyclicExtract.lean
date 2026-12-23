import Quasigroup.CyclicQuotient

/-! Carry the first successful guess and the finite lookups forward without choosing a surjection from an existence theorem. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

variable [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y]
  (S : List G) (x : X) (y : Y)

variable (all : groupOf S = ⊤) (gen : Spans G x) (ok : single S x y = true)

variable (L : List Y) (found : (seek S x L).isSome = true)

def selectedImage := (seek S x L).get found

include found in
theorem valid : ontoTest S x (selectedImage S x L found) = true :=
  List.find?_some (Option.some_get found).symm

def recovered := answer S x _ all gen (valid S x L found)

include all gen found in
theorem recovered_onto : Function.Surjective (recovered S x all gen L found) :=
  onto S x _ all gen (valid S x L found)

include all gen found in
theorem recovered_law (g : G) (a : X) :
    recovered S x all gen L found (g • a) = g • recovered S x all gen L found a :=
  equivariant S x (selectedImage S x L found) all gen
    (by have t := valid S x L found; rw [ontoTest,Bool.and_eq_true] at t; exact t.1) g a

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y] [DistribMulAction G X] [DistribMulAction G Y] in
theorem work_bound {p a b : ℕ} (hx : Fintype.card X ≤ p^a) (hy : Fintype.card Y ≤ p^b) :
    Fintype.card (X × Y) ≤ p^(a+b) := by
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul hx hy

end QIso.CyclicScan
