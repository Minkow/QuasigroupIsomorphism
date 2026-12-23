import Quasigroup.CliffordOrbit

/-! The orbit of one isotypic component, with no preferred irreducible decomposition. Its members are independent and have the same additive group. -/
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

variable (S : Submodule R V)

abbrev Positions := ↥(A.orbit S)

def permute (g : G) : Equiv.Perm (A.Positions S) where
  toFun i := ⟨A.move g i.val,A.next g i.property⟩
  invFun i := ⟨A.move g⁻¹ i.val,A.next g⁻¹ i.property⟩
  left_inv i := Subtype.ext (A.move_move _ _)
  right_inv i := Subtype.ext (by simp only [double_move,mul_inv_cancel,one_move])

def cells (i : A.Positions S) := i.val

theorem carried (g : G) (i : A.Positions S) (x : V) (e : x ∈ A.cells S i) :
    A.act g x ∈ A.cells S (A.permute S g i) := by
  change A.act g x ∈ A.move g i.val
  rwa [mem_move,cancel]

def back (i : A.Positions S) : A.cells S i ≃+ S := by
  have h : ∃ g, A.move g S = i.val := i.property
  exact ((A.slide h.choose S).trans (LinearEquiv.ofEq _ _ h.choose_spec).toAddEquiv).symm

variable (h : A.Irreducible) (c : S ∈ isotypicComponents R V)

include c in
theorem independent : iSupIndep (A.cells S) := by
  apply (sSupIndep_iff (A.orbit S)).mp
  apply (sSupIndep_isotypicComponents R V).mono
  rintro _ ⟨g,rfl⟩
  exact A.is_component g c

include h c in
theorem whole : ⨆ i, A.cells S i = ⊤ := by
  have t := A.span h (bot_lt_isotypicComponents c).ne'
  rw [sSup_eq_iSup'] at t
  exact t

end Motion

end QIso.Clifford

