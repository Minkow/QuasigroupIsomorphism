import Quasigroup.CliffordCopies

/-! The translates of any nonzero submodule span the ambient space under an irreducible additive action. Only the normalized ring and its invariant lattice are used. -/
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

def Irreducible : Prop :=
  ∀ U : AddSubgroup V, (∀ g, ∀ x ∈ U, A.act g x ∈ U) → U = ⊥ ∨ U = ⊤

@[simp] theorem one_move (S : Submodule R V) : A.move 1 S = S := by
  ext x
  rw [mem_move,inv_one,map_one]
  rfl

@[simp] theorem double_move (g h : G) (S : Submodule R V) :
    A.move g (A.move h S) = A.move (g*h) S := by
  ext x
  rw [mem_move,mem_move,mem_move,mul_inv_rev,map_mul]
  rfl

def orbit (S : Submodule R V) := Set.range (fun g => A.move g S)

theorem start (S : Submodule R V) : S ∈ A.orbit S := ⟨1,A.one_move S⟩

theorem next (g : G) (h : T ∈ A.orbit S) : A.move g T ∈ A.orbit S := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨g*k,(A.double_move g k _).symm⟩

theorem stable (S : Submodule R V) (g : G) :
    A.move g (sSup (A.orbit S)) ≤ sSup (A.orbit S) := by
  change A.push g (sSup _) ≤ _
  rw [OrderIso.map_sSup]
  exact iSup₂_le (fun _ h => le_sSup (A.next g h))

theorem span (h : A.Irreducible) (z : S ≠ ⊥) : sSup (A.orbit S) = ⊤ := by
  let U := sSup (A.orbit S)
  have m : S ≤ U := le_sSup (A.start S)
  have t (g : G) (x : V) (a : x ∈ U.toAddSubgroup) : A.act g x ∈ U.toAddSubgroup :=
    A.stable S g ((A.mem_move g U _).mpr (by rw [cancel]; exact a))
  rcases h U.toAddSubgroup t with b|b
  · exact (z (bot_unique fun x e => (show x ∈ (⊥ : AddSubgroup V) from
      b ▸ (show x ∈ U.toAddSubgroup from m e)))).elim
  exact top_unique (fun x _ => show x ∈ U.toAddSubgroup from b.symm ▸ AddSubgroup.mem_top _)

theorem semisimple [Nontrivial V] [Finite V] (h : A.Irreducible) : IsSemisimpleModule R V := by
  obtain ⟨U,a⟩ := IsAtomic.exists_atom (Submodule R V)
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  apply top_unique
  refine (A.span h a.ne_bot).ge.trans (sSup_le_sSup ?_)
  rintro _ ⟨g,rfl⟩
  exact A.simple g U (isSimpleModule_iff_isAtom.mpr a)

end Motion

end QIso.Clifford

