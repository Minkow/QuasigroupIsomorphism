import Quasigroup.CliffordPrimitive

/-! On a homogeneous restriction, equality of two operators on one simple submodule implies equality everywhere, even if the simple submodule is proper. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

namespace Motion
variable (A : Motion G R V) {S T : Submodule R V}

variable [Finite V] [Nontrivial V] (h : A.Irreducible) (p : A.Primitive)
include h p

theorem detect (s : IsSimpleModule R S) {r t : R} (u : ∀ y : S, r • y.val = t • y.val)
    (x : V) : r • x = t • x := by
  obtain ⟨_,⟨e⟩⟩ := A.copies h p S s
  apply e.injective
  rw [map_smul,map_smul]
  exact funext (fun i => Subtype.ext (u (e x i)))

end Motion

end QIso.Clifford

