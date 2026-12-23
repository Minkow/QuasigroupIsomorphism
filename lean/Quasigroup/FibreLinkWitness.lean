import Quasigroup.FibreLinkComparison

/-! Scan a finite list for the first nonempty entry. Retain its original index and the coset representative, without expanding the subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
namespace Matrix
variable (T : I → State G) (U : List I)

def seek := U.find? fun i => (T i).isSome

def pick (h : (seek T U).isSome) : {q : I × G // ∃ L, T q.1 = some (q.2,L)} := by
  let i := (seek T U).get h
  have e : U.find? (fun i => (T i).isSome) = some i := (Option.some_get h).symm
  have p := List.find?_some e
  exact ⟨(i,((T i).get p).1),((T i).get p).2,(Option.some_get p).symm⟩

theorem found {P : G → Prop} {s : State G} (h : (reply s).Correct P)
    {g : G} (ok : P g) : s.isSome := by
  cases s with
  | none => exact False.elim ((h g).mp ok)
  | some y => rfl

theorem yes {P : G → Prop} {s : State G} (h : (reply s).Correct P)
    {g : G} (e : ∃ L, s = some (g,L)) : P g := by
  obtain ⟨L,rfl⟩ := e
  exact Reply.contains h

end Matrix
end QIso.FibreLink

