import Quasigroup.MillerNext

/-! The family of all table isomorphisms with prescribed point images is a possibly empty coset. This is the precise justification for joining the results of the choices at a root. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
namespace Partial
variable (P Q : Table α) (s : Partial α)

def allows (f : Perm α) := P.Iso Q f ∧ s.agrees f

omit [Fintype α] [DecidableEq α] in
theorem ternary (a b c : Perm α) (u : s.allows P Q a) (v : s.allows P Q b)
    (w : s.allows P Q c) : s.allows P Q (a*b⁻¹*c) := by
  refine ⟨P.iso_trans P Q (e := c.trans b.symm) (f := a)
    (P.iso_trans Q P w.1 (P.iso_symm Q v.1)) u.1,?_⟩
  intro x hx
  rw [Perm.mul_apply,Perm.mul_apply,← w.2 x hx,v.2 x hx,Perm.inv_apply_self]
  exact (v.2 x hx).symm.trans (u.2 x hx)

def goal := Soluble.ternary (s.allows P Q) (s.ternary P Q)

omit [Fintype α] in
theorem add_iff (hx : x ∉ s.keys) (hy : y ∉ s.used) (f : Perm α) :
    (s.put hx hy).allows P Q f ↔ s.allows P Q f ∧ f x = y := by
  rw [allows,allows,put_iff,and_assoc]

omit [Fintype α] [DecidableEq α] in
theorem forced (u : s.allows P Q f) (i : x ∈ s.keys) (j : y ∈ s.keys) :
    f (P.mul x y) = Q.mul (s.imageAt x) (s.imageAt y) := by
  rw [u.1,u.2 x i,u.2 y j]

abbrev consistent :=
  ∀ x ∈ s.keys, ∀ y ∈ s.keys, P.mul x y ∈ s.keys →
    s.imageAt (P.mul x y) = Q.mul (s.imageAt x) (s.imageAt y)

omit [Fintype α] [DecidableEq α] in
theorem required (u : s.allows P Q f) : s.consistent P Q :=
  fun _ i _ j k => (u.2 _ k).trans (s.forced P Q u i j)

end Partial

end QIso.Miller

