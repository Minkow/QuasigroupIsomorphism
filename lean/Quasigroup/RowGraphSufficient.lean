import Quasigroup.RowGraphRelation

/-! The converse reads the forced map from the graph. Projection onto the generated target proves surjectivity. This includes an empty initial assignment. -/
set_option autoImplicit false
namespace QIso.RowGraph
open Glue Equiv Function
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
    (P : Table α) (Q : Table β) (e : α ≃ β) (A : Set α)
set_option maxHeartbeats 2800000
variable {P Q e A} {D : α → β → Prop}

theorem sufficient (h : Valid D (graph P Q e A)) : Extends P Q e A D := by
  classical
  let R := graph P Q e A
  have line (x : α) (p : x ∈ P.gen A) : ∃ y, (x,y) ∈ R := by
    have t : x ∈ Prod.fst '' R := (Set.ext_iff.mp (left P Q e A) x).mpr p
    obtain ⟨⟨a,b⟩,u,rfl⟩ := t
    exact ⟨b,u⟩
  let f (x : α) := if p : x ∈ P.gen A then (line x p).choose else e x
  have pair_in (x : α) (p : x ∈ P.gen A) : (x,f x) ∈ R := by
    rw [show f x = _ from dif_pos p]
    exact (line x p).choose_spec
  have value (x : α) (p : x ∈ P.gen A) (y : β) (v : (x,y) ∈ R) : f x = y :=
    congrArg Prod.snd (h.1 (pair_in x p) v rfl)
  refine ⟨f,⟨⟨?_,?_,?_⟩,?_⟩,fun x p => value x (P.seed A p) _ (original _ _ _ _ p),
    fun x p => h.2.2 _ (pair_in x p)⟩
  · intro x p
    exact (Set.ext_iff.mp (right P Q e A) _).mp ⟨_,pair_in x p,rfl⟩
  · intro x p y q eq
    exact congrArg Prod.fst (h.2.1 (pair_in x p) (pair_in y q) eq)
  · intro y q
    obtain ⟨⟨x,z⟩,p,rfl⟩ := (Set.ext_iff.mp (right P Q e A) _).mpr q
    have a := (Set.ext_iff.mp (left P Q e A) x).mp ⟨_,p,rfl⟩
    exact ⟨x,a,value _ a z p⟩
  intro x p y q
  exact value _ (P.gen_closed A p q) _ ((pair P Q).gen_closed _ (pair_in _ p) (pair_in _ q))

theorem criterion : Valid D (graph P Q e A) ↔ Extends P Q e A D :=
  ⟨sufficient,necessary⟩

end QIso.RowGraph

