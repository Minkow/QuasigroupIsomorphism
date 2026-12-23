import Quasigroup.MedianIndex

/-! In the absence of a defect the selected relation gives a homomorphism. The sum expression also has a defined value on invalid inputs. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y]
  {U : AddSubgroup (X × Y)} {P : Finset (X × Y)} {xs : List X}

def Clean (xs : List X) (P : Finset (X × Y)) :=
  (∀ y ∈ values P, y = 0) ∧ (∀ f ∈ tests xs P, f = 0)

instance cleanDecidable (xs : List X) (P : Finset (X × Y)) : Decidable (Clean xs P) :=
  inferInstanceAs (Decidable ((∀ y ∈ values P, y = 0) ∧ (∀ f ∈ tests xs P, f = 0)))

def read (P : Finset (X × Y)) (x : X) := ∑ z ∈ P.filter (fun z => z.1 = x), z.2

variable (full : ∀ x, x ∈ xs) (rep : Names P U) (clean : Clean xs P)
include full rep clean

theorem read_mem (x : X) : (x,read P x) ∈ U := by
  obtain ⟨y,h⟩ := (mem_domain U x).mp (by rw [onto full rep clean.2]; exact AddSubgroup.mem_top _)
  suffices e : read P x = y by rwa [e]
  unfold read
  apply sum_eq_single_of_mem (s := P.filter (fun z => z.1 = x))
    (f := Prod.snd) (x,y) (mem_filter.mpr ⟨(rep _).mpr h,rfl⟩)
  rintro ⟨z,w⟩ e ne
  obtain ⟨i,j⟩ := mem_filter.mp e
  change z = x at j
  subst z
  exact (ne (Prod.ext rfl (functional U (unique_outputs rep clean.1) ((rep _).mp i) h))).elim

theorem read_iff (x : X) (y : Y) : (x,y) ∈ U ↔ read P x = y := by
  constructor
  · exact fun h => functional U (unique_outputs rep clean.1) (read_mem full rep clean _) h
  rintro rfl
  exact read_mem full rep clean _

theorem read_add (x y : X) : read P (x+y) = read P x + read P y :=
  (read_iff full rep clean _ _).mp
    (U.add_mem (read_mem full rep clean x) (read_mem full rep clean y))

def unpack (full : ∀ x, x ∈ xs) (rep : Names P U) (clean : Clean xs P) :=
  AddMonoidHom.mk' (read P) (read_add full rep clean)

theorem graph : (unpack full rep clean).graph = U := by
  ext ⟨x,y⟩
  exact (AddMonoidHom.mem_graph.trans (read_iff full rep clean x y).symm)

end QIso.Median

