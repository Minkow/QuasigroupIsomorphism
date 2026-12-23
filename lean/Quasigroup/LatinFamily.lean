import Quasigroup.LatinRelation

/-! A single group on 3n points represents either autotopisms or all role-changing autotopisms. Each nonempty comparison is a right-parameterized coset of this source group. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
variable {σ τ : Roles} {p q : Labels α} {a : Triple α}
  {g h : Perm (Point α)} (d : Miller.Order α)

inductive Mode
  | isotopy
  | mainClass

namespace Mode
variable (m : Mode)
omit [Fintype α] [DecidableEq α]

def accepts : Mode → Roles → Prop
  | .isotopy, σ => σ = 1
  | .mainClass, _ => True

def Rel (P Q : Table α) (g : Perm (Point α)) :=
  ∃ σ, m.accepts σ ∧ ∃ p, Valid P Q σ p ∧ act σ p = g

theorem refl (P : Table α) : m.Rel P P 1 :=
  ⟨1,by cases m <;> trivial,_,Valid.one P,Equiv.ext (fun _ => rfl)⟩

theorem comp (v : m.Rel Q R g) (u : m.Rel P Q h) : m.Rel P R (g*h) := by
  obtain ⟨σ,a,p,i,rfl⟩ := v
  obtain ⟨τ,b,q,j,rfl⟩ := u
  refine ⟨σ*τ,?_,_,i.mul j,(act_mul _ _ _ _).symm⟩
  cases m with
  | isotopy => exact (congrArg₂ (· * ·) a b).trans (one_mul _)
  | mainClass => trivial

theorem inv (v : m.Rel P Q g) : m.Rel Q P g⁻¹ := by
  obtain ⟨σ,a,p,i,rfl⟩ := v
  refine ⟨σ⁻¹,?_,_,i.inv,(act_inv _ _).symm⟩
  cases m with
  | isotopy => exact (congrArg Inv.inv a).trans inv_one
  | mainClass => trivial

def aut (P : Table α) : Subgroup (Perm (Point α)) where
  carrier := m.Rel P P
  one_mem' := m.refl P
  mul_mem' := m.comp
  inv_mem' := m.inv

def goal (P Q : Table α) : Schreier.Goal (Perm (Point α)) where
  source := m.aut P
  accepts := m.Rel P Q
  cosets r v g := by
    constructor
    · exact fun u => m.comp (m.inv v) u
    intro h
    have t := m.comp v (show m.Rel P P (r⁻¹*g) from h)
    rwa [mul_inv_cancel_left] at t

end Mode

end QIso.Latin

