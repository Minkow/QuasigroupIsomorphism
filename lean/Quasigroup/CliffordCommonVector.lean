import Quasigroup.CliffordDetect

/-! In a semisimple module, a fixed nonzero vector in every nonzero submodule of a given summand proves simplicity. Detection of individual ring elements only requires homogeneity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

theorem simple_of_common [IsSemisimpleModule R V] (L : Submodule R V)
    (a : L ≠ ⊥) (x : V) (nz : x ≠ 0)
    (all : ∀ S : Submodule R V, S ≤ L → S ≠ ⊥ → x ∈ S) : IsSimpleModule R L := by
  apply isSimpleModule_iff_isAtom.mpr
  refine ⟨a,?_⟩
  intro S h
  by_contra pos
  have m := all S h.le pos
  obtain ⟨T,c⟩ := exists_isCompl S
  have ne : T ⊓ L ≠ ⊥ := by
    intro e
    apply h.not_ge
    intro y hy
    obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp
      (show y ∈ S ⊔ T by rw [c.sup_eq_top]; exact Submodule.mem_top)
    have z : t ∈ T ⊓ L := ⟨ht,by simpa only [add_sub_cancel_left] using L.sub_mem hy (h.le hs)⟩
    rw [e,Submodule.mem_bot] at z
    rwa [z,add_zero]
  exact nz (Submodule.disjoint_def.mp c.disjoint _ m (all _ inf_le_right ne).1)

namespace Motion
variable (A : Motion G R V)
variable [Finite V] [Nontrivial V] (h : A.Irreducible) (p : A.Primitive)
include h p

theorem detects_operator (S : Submodule R V) (e : S ≠ ⊥) {r : R} {x : V}
    (nz : r • x ≠ 0) : ∃ y ∈ S, r • y ≠ 0 := by
  by_contra! l
  obtain ⟨T,u,b⟩ := (eq_bot_or_exists_atom_le S).resolve_left e
  have an (y : T) : r • y.val = (0 : R) • y.val := by
    rw [zero_smul]
    exact l _ (b y.property)
  exact nz ((A.detect h p (isSimpleModule_iff_isAtom.mpr u) an x).trans (zero_smul _ _))

end Motion

end QIso.Clifford

