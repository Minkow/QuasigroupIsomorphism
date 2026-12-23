import Quasigroup.TallyBatch

/-! Erasing an instrumented list and applying the original length test gives exactly the old branch list in its original order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
variable {l : List Axis.{u}}
omit [Fintype α]

namespace Batch

theorem cap_eq {V : View C Q} (B : Batch D Q) {xs : List (View D Q)}
    (e : B.raw.map Item.value = xs) {safe hit} :
    B.release k = (Fork.cap V k xs safe hit).branches := by
  simp only [release,e,Fork.cap]
  split <;> rfl

theorem indexed {V : View C Q} {I : Type v} (B : Batch D Q) (A : Finset I)
    {u : I → View D Q} (e : B.raw.map Item.value = A.toList.map u) {safe hit} :
    B.release k = (Fork.indexed V k A u safe hit).branches :=
  cap_eq B e

def one (v : View D Q) : Batch D Q := ⟨0,[Item.simple v]⟩

theorem single (v : View D Q) : (one v).release 1 = [v] := by
  simp [one,release,Item.simple]

theorem one_good (v : View D Q) (p : 0 < n) : (one v).Good s l n z := by
  refine ⟨Nat.zero_le _,pow_pos p _,?_⟩
  intro a h
  obtain rfl := List.mem_singleton.mp h
  exact Item.plain v

theorem raw_map {I : Type v} {f : I → Item D Q} {r : List I}
    (a : ∀ i, (f i).Good s l n z) :
    ∀ x ∈ r.map f, x.Good s l n z := by
  intro x i
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp i
  exact a _

end Batch

end QIso.Follow.Tally

