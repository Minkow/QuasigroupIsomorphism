import Quasigroup.InterpolateComplete
import Quasigroup.InterpolateWords

/-! From a wide list and an anchor, keep only a short spanning list of differences with compatible labels. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}

def basis (u : X) (l : List X) := extra [] (l.map fun x => x-u)

theorem basis_spans {l : List X} (u : X) (wide : Wide b l) :
    Fintype.card X < 4*b*Nat.card (gen (basis u l)) := by
  apply wide _ u
  intro x h
  have k := spans [] (l.map fun y => y-u) (x-u) (List.mem_map.mpr ⟨x,h,rfl⟩)
  rw [List.append_nil] at k
  exact k

theorem source {u z : X} {l : List X} (hz : z ∈ basis u l) : ∃ x ∈ l, x-u = z :=
  List.mem_map.mp ((extracted [] _).subset hz)

def seeds (E : Finset (X × Y)) (a : X × Y) :=
  words (E.image fun p => p-a) (Fintype.card X).log2

omit [Fintype Y] in
theorem find_seed {l : List X} {E : Finset (X × Y)}
    (f : X →+ Y) (c : Y) (u : X) (h : ∀ x ∈ l, (x,f x+c) ∈ E) :
    tag f (basis u l) ∈ seeds E (u,f u+c) := by
  apply includes
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    obtain ⟨x,hx,rfl⟩ := source hz
    refine mem_image.mpr ⟨_,h x hx,?_⟩
    exact Prod.ext rfl (by simp [map_sub])
  rw [tag,List.length_map]
  exact Nat.le_of_lt_succ (short_list [] _)

theorem find_option {l : List X} (f : X →+ Y) (u : X) (wide : Wide b l)
    (full : ∀ x, x ∈ xs) :
    ⇑f ∈ options b xs (tag f (basis u l)) := by
  apply complete full (agrees f _)
  rw [tagged]
  exact basis_spans _ wide

end QIso.Interpolate

