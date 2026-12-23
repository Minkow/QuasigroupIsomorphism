import Quasigroup.InterpolateDecode

/-! Enumerate output values only for prescribed extra generators. The order is supplied by the completion scan. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t

variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y] [Fintype Y]

def tag (f : X → Y) (l : List X) := l.map fun x => (x,f x)

def labels (Y : Type v) [Fintype Y] [DecidableEq Y] : List X → Finset (List (X × Y))
  | [] => {[]}
  | x::l =>
    let V := labels Y l
    univ.biUnion fun y => V.image fun s => (x,y)::s

theorem present (f : X → Y) (l : List X) : tag f l ∈ labels Y l := by
  induction l with
  | nil => exact mem_singleton_self _
  | cons x l ih =>
    exact mem_biUnion.mpr ⟨f x,mem_univ _,mem_image.mpr ⟨_,ih,rfl⟩⟩

theorem label_cost (l : List X) : (labels Y l).card ≤ Fintype.card Y^l.length := by
  induction l with
  | nil => simp [labels]
  | cons x l ih =>
    rw [labels,List.length_cons,pow_succ']
    exact (card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans ih)).trans_eq
      (by rw [card_univ])

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
theorem tagged (f : X → Y) (l : List X) : input (tag f l) = l := by
  simp [input,tag,Function.comp_def]

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
theorem agrees [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) (l : List X) :
    matchesOn f (tag f l) := by
  intro p h
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  rfl

end QIso.Interpolate

