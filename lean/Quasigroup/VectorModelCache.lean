import Quasigroup.VectorModelDeck

/-! Tabulate a function on the supplied deck. Lookups use the stored pairs, with a proof that the missing-key branch is unreachable even for a noncanonical order. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Shifts Short FlagScan
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {S : List G} {e : G → I → R} {ρ : G →* Equiv.Perm I}
set_option maxHeartbeats 720000

variable {X : Type u} {Y : Type v} {K : Type t} {D : K → Type l}

@[noinline] def store (O : Deck X) (f : X → Y) := O.entries.map fun x => (x,f x)

theorem lookup (O : Deck X) (f : X → Y) (x : X) :
    letI := O.dec
    (store O f).lookup x = some (f x) := by
  letI := O.dec
  change (store O f).lookup x = some (f x)
  cases e : (store O f).lookup x with
  | none =>
    have h := List.lookup_eq_none_iff.mp e (x,f x) (List.mem_map.mpr ⟨x,O.all _,rfl⟩)
    simp at h
  | some y =>
    obtain ⟨L,M,t,_⟩ := List.lookup_eq_some_iff.mp e
    have m : (x,y) ∈ store O f := by rw [t]; simp
    obtain ⟨z,_,h⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl

def fetch (O : Deck X) (f : X → Y) (L : List (X × Y)) : X → Y :=
  letI := O.dec
  fun x => match L.lookup x with
    | some y => y
    | none => f x

theorem fetch_eq (O : Deck X) (f : X → Y) : fetch O f (store O f) = f := by
  letI := O.dec
  funext x
  unfold fetch
  rw [lookup O f x]

end QIso.VectorModel

