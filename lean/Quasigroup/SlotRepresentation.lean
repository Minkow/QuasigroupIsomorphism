import Quasigroup.ConjugateTest
import Quasigroup.CrossAction

/-! The point stabilizer acts on the entire additive space of a
slot. Representatives only need to multiply after projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Slots
open Gluing
universe u v w t s
variable {I : Type u} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {S : Slots N p} {i : I}
    {H : Type v} [Group H] {f : H →* B}

local notation "End" => AddMonoid.End

theorem back_eq {g h : G} (e : π g = π h) : S.back g = S.back h := by
  obtain ⟨x,rfl⟩ := N.fiber g h e
  rw [S.mul,S.fixed,Function.comp_id]

def Stays (S : Slots N p) (i : I) (f : H →* B) :=
  ∀ h, ∃ g, π g = f h ∧ S.back g i = i

namespace Stays
variable (d : S.Stays i f)

def rep (h : H) := (d h).choose

theorem projects (h : H) : π (d.rep h) = f h := (d h).choose_spec.1

theorem fixed (h : H) : S.back (d.rep h) i = i := (d h).choose_spec.2

variable [DecidableEq I]

def entry (h : H) : End (E i) :=
  AddMonoidHom.mk' (fun x => N.action p (d.rep h) (Pi.single i x) i)
    (fun _ _ => by simp only [Pi.single_add,map_add,Pi.add_apply])

theorem coord (h : H) (x : Space E) : d.entry h (x i) = N.action p (d.rep h) x i := by
  have z : (Pi.single i (x i)-x : Space E) (S.back (d.rep h) i) = 0 := by
    rw [d.fixed,Pi.sub_apply,Pi.single_eq_same,sub_self]
  have eq := S.single (d.rep h) _ i z
  rw [map_sub,Pi.sub_apply,sub_eq_zero] at eq
  exact eq

def action : H →* End (E i) where
  toFun := d.entry
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    change N.action p (d.rep 1) (Pi.single i x) i = x
    rw [N.independent p (h := 1) (by rw [d.projects,map_one,map_one]),
      N.id,LinearMap.id_apply,Pi.single_eq_same]
  map_mul' h k := by
    apply AddMonoidHom.ext
    intro x
    change N.action p (d.rep (h*k)) (Pi.single i x) i =
      d.entry h (N.action p (d.rep k) (Pi.single i x) i)
    rw [d.coord,N.independent p (h := d.rep h * d.rep k)
      (by rw [map_mul,d.projects,d.projects,d.projects,map_mul]),N.mul,LinearMap.comp_apply]

def localRep : Cross.Rep H (E i) := d.action.toHomUnits

theorem at_slot {h : H} {g : G} (e : π g = f h) (x : Space E) :
    N.action p g x i = Cross.act d.localRep h (x i) := by
  rw [N.independent p (e.trans (d.projects h).symm),←d.coord]
  rfl

end Stays

end QIso.Glue.Active.Slots
