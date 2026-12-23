import Quasigroup.ProjectedGenerators
import Quasigroup.SingleOrbit

/-! The residual representation on the actual projected group is a
section of a permutation representation of degree at most |J| n^(ca).
Constructing it requires no choice of bases in the individual rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

open Module
namespace Laws
variable (U : Laws N L) (S : Slots N p) [DecidableEq I] [DecidableEq J] (a : ℕ)

def fullRep : U.answer S a →* End (ZMod p) (Space L.D) where
  toFun b := U.onD (U.choose S a b)
  map_one' := by
    rw [U.descends (g := U.choose S a 1) (h := 1) (by rw [U.chosen,map_one]; rfl)]
    exact U.on_id
  map_mul' b c := by
    have eq : π (U.choose S a (b*c)) = π (U.choose S a b * U.choose S a c) := by
      rw [map_mul,U.chosen,U.chosen,U.chosen]; rfl
    rw [U.descends eq]
    exact U.on_mul _ _

def rowPerm (b : U.answer S a) : Equiv.Perm J where
  toFun := U.back (U.choose S a b)
  invFun := U.back (U.choose S a b)⁻¹
  left_inv x := by
    change (U.back (U.choose S a b)⁻¹ ∘ U.back (U.choose S a b)) x = x
    rw [← U.mul,mul_inv_cancel,U.id]
    rfl
  right_inv x := by
    change (U.back (U.choose S a b) ∘ U.back (U.choose S a b)⁻¹) x = x
    rw [← U.mul,inv_mul_cancel,U.id]
    rfl

def positionsRep := Single.action (U.fullRep S a) (U.rowPerm S a)
    (fun b => (U.motion S (U.choose S a b)).second)

variable [Fintype J] [∀ i, Finite (E i)]

def origin : Origin (U.positionsRep S a) (U.representation S a) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  let P := Single.origin (U.fullRep S a) (U.rowPerm S a)
    (fun b => (U.motion S (U.choose S a b)).second)
  exact P.quotient (Clear L a) (Image L) (U.representation S a)
    (fun b => (U.motion S (U.choose S a b)).restrict a) (fun _ => rfl)

omit [DecidableEq I] in
theorem degree {n c : ℕ} (limit : ∀ j, (strip j).card ≤ a) (pos : 0 < n)
    (bound : ∀ i, Nat.card (E i) ≤ n ^ c) :
    Nat.card (Single.Atoms L.D) ≤ Nat.card J * n^(c*a) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  refine Single.count.trans ?_
  rw [Nat.card_eq_fintype_card (α := J)]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun j _ => L.quotient_size j (limit j) pos bound)).trans_eq
    (by rw [Finset.card_univ,smul_eq_mul])

end Laws
end QIso.Glue.Active
