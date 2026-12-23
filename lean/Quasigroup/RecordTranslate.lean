import Quasigroup.FormalRecords
import Mathlib.Tactic.Group

/-! A comparison of two formal translates invokes the original
comparison once, including the conjugation of its generator list. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]

def change (a b g : G) := b⁻¹*(g*a)

def changeList (a : G) (S : List G) := S.map (MulAut.conj a⁻¹)

def changeState (a b : G) (s : State G) : State G :=
  s.map fun t => (change a b t.1,changeList a t.2)

theorem change_subgroup (a : G) (S : List G) :
    groupOf (changeList a S) = (groupOf S).map (MulAut.conj a⁻¹).toMonoidHom := by
  rw [groupOf,groupOf,MonoidHom.map_closure]
  congr 1
  ext g
  exact List.mem_map

theorem change_coset (a b r : G) (S : List G) (g : G) :
    change a b g ∈ coset (change a b r) (groupOf (changeList a S)) ↔
      g ∈ coset r (groupOf S) := by
  have eq : (change a b r)⁻¹*change a b g = (MulAut.conj a⁻¹) (r⁻¹*g) := by
    rw [change,change,MulAut.conj_apply]
    group
  rw [change_subgroup]
  change (change a b r)⁻¹*change a b g ∈ (groupOf S).map (MulAut.conj a⁻¹).toMonoidHom ↔ r⁻¹*g ∈ groupOf S
  rw [eq,Subgroup.mem_map]
  exact ⟨fun ⟨_,m,h⟩ => (MulAut.conj a⁻¹).injective h ▸ m,fun h => ⟨_,h,rfl⟩⟩

theorem change_result (a b : G) (s : State G) (g : G) :
    (reply (changeState a⁻¹ b⁻¹ s)).denotes g ↔ (reply s).denotes (change a b g) := by
  have eq : change a⁻¹ b⁻¹ (change a b g) = g := by rw [change,change]; group
  match s with
  | none => exact Iff.rfl
  | some (r,S) =>
    have e := change_coset a⁻¹ b⁻¹ r S (change a b g)
    rw [eq] at e
    exact e

namespace Relation
variable {R : Type v} (A : Relation G R) (solveOne : G → List G → R → R → State G)

def compare (r : G) (S : List G) (a b : G) (x y : R) :=
  changeState a⁻¹ b⁻¹ (solveOne (change a b r) (changeList a S) x y)

theorem compare_ok (ok : ∀ r S x y, (reply (solveOne r S x y)).Correct
    (fun g => g ∈ coset r (groupOf S) ∧ A.allows x y g))
    (r : G) (S : List G) (a b : G) (x y : R) :
    (reply (compare solveOne r S a b x y)).Correct (point r S (A.tag a x) (A.tag b y)).accepts := by
  intro g
  rw [A.translated_point,compare,change_result,←ok]
  exact and_congr (change_coset a b r S g).symm Iff.rfl

end Relation
end QIso.Records
