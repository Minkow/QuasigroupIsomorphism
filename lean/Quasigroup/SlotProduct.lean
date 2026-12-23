import Quasigroup.SlotRepresentation
import Quasigroup.CubicTest

/-! Transfer the product of local differences to a triple in
the original extension. Projected equalities suffice. -/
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

open Planes.PlanarSL
variable [DecidableEq I] {T : Fin 3 → H} {g h k : G}

namespace Stays
variable (d : S.Stays i f)

include d in
omit [DecidableEq I] in
theorem keeps {g : G} {x : H} (e : π g = f x) : S.back g i = i := by
  rw [back_eq (e.trans (d.projects x).symm),d.fixed]

theorem difference {g : G} {x : H} (e : π g = f x) (y : Space E) :
    Gluing.diff (N.action p g) y i = (Cross.act d.localRep x-1) (y i) := by
  change N.action p g y i - y i = Cross.act d.localRep x (y i) - y i
  rw [d.at_slot e]

theorem triple_test (a : π g = f (T 0)) (b : π h = f (T 1)) (c : π k = f (T 2))
    (zero : product3 d.localRep T = 0) : S.test g h k i := by
  refine ⟨d.keeps a,d.keeps b,d.keeps c,fun x => ?_⟩
  rw [Gluing.triple,LinearMap.comp_apply,LinearMap.comp_apply,
    d.difference a,d.difference b,d.difference c,Pi.single_eq_same]
  exact congrArg (fun z : End (E i) => z x) zero

theorem test_of_first {x y z : H} (a : π g = f x) (b : π h = f y) (c : π k = f z)
    (one : Cross.act d.localRep x = 1) : S.test g h k i := by
  refine ⟨d.keeps a,d.keeps b,d.keeps c,fun _ => ?_⟩
  rw [Gluing.triple,LinearMap.comp_apply,d.difference a,one,sub_self]
  rfl

end Stays

end QIso.Glue.Active.Slots
