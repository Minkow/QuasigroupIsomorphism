import Quasigroup.InterpolateSeeds
import Quasigroup.InterpolateAccept
import Quasigroup.SamplerShortcut

/-! Try anchors and short lists of labeled differences from each translate of one sample. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}

def pairs (R : X → Finset Y) (P : List X) : Finset (X × Y) :=
  P.toFinset.biUnion fun x => (R x).image fun y => (x,y)

omit [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] in
theorem available {x : X} {y : Y} {P : List X} (m : y ∈ R x) (n : x ∈ P) :
    (x,y) ∈ pairs R P := mem_biUnion.mpr
  ⟨x,List.mem_toFinset.mpr n,mem_image.mpr ⟨y,m,rfl⟩⟩

def atAnchor (b : ℕ) (xs : List X) (E : Finset (X × Y)) (a : X × Y) : Finset (X → Y) :=
  (seeds E a).biUnion fun s =>
    (options b xs s).image fun f x => f (x-a.1) + a.2

def perShift (b : ℕ) (xs : List X) (E : Finset (X × Y)) :=
  E.biUnion (atAnchor b xs E)

def candidates (b : ℕ) (xs : List X) (R : X → Finset Y) :=
  let P := plan b xs
  univ.biUnion fun a => perShift b xs (pairs R (shift a P))

theorem witnesses {L : X →+ Y} {c : Y} {l : List X} {E : Finset (X × Y)}
    (full : ∀ x, x ∈ xs) (ne : l ≠ []) (wide : Wide b l)
    (h : ∀ x ∈ l, (x,L x+c) ∈ E) : (fun x => L x+c) ∈ perShift b xs E := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil l ne
  refine mem_biUnion.mpr ⟨_,h u hu,mem_biUnion.mpr ⟨_,find_seed L c u h,
    mem_image.mpr ⟨_,find_option L u wide full,?_⟩⟩⟩
  funext x
  change L (x-u)+(L u+c) = L x+c
  rw [map_sub]; abel

theorem no_loss {f : X → Y} (hb : 0 < b) (full : ∀ x, x ∈ xs)
    (aff : Aff f) (en : Enough b R f) : f ∈ candidates b xs R := by
  obtain ⟨L,c,h⟩ := aff
  obtain ⟨a,l,ne,w,v⟩ := capture (A := winning R f) hb full en
  rw [show f = (fun x => L x+c) from funext h]
  refine mem_biUnion.mpr ⟨a,mem_univ _,witnesses full ne w ?_⟩
  intro x hx
  rw [← h x]
  exact available ((win_iff _ _ _).mp (v _ hx).1) (v _ hx).2

end QIso.Interpolate

