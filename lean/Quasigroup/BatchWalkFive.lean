import Quasigroup.BatchSeedClose
import Mathlib.Data.ZMod.Basic

/-! A single extra root in order five. The two growth rounds agree exactly and reach the whole table. The stationary round detects an obstruction. -/
set_option autoImplicit false
namespace QIso.BatchWalk
open Glue Grow BatchSeed
namespace Five

abbrev M := ZMod 5

def plus : Table M where
  mul x y := x + y
  left x := (Equiv.addLeft x).bijective
  right y := (Equiv.addRight y).bijective

def change : Table M where
  mul x y := (Equiv.swap 3 4 x) + y
  left x := (Equiv.addLeft (Equiv.swap 3 4 x)).bijective
  right y := (Equiv.swap 3 4 |>.trans (Equiv.addRight y)).bijective

def seed : Finset M := {0,1}
def half : Finset M := {0,1,2}

theorem old : expand plus seed = half ∧ expand change seed = half := by decide
theorem new : expand plus half = Finset.univ ∧ expand change half = Finset.univ := by decide
theorem equal : ∀ x ∈ half, ∀ y : M, plus.mul x y = change.mul x y := by decide
theorem failed : plus.mul 3 0 ≠ change.mul 3 0 := by decide

theorem stop (P : Table M) (h : expand P seed = half) (q : expand P half = Finset.univ) :
    layer P ↑seed 1 = ↑half ∧ layer P ↑seed 2 = Set.univ := by
  rw [←layers,←layers]
  simp only [fill,h,q,Finset.coe_univ,true_and]

theorem no : ¬ ∃ f, RowMap plus change ↑seed ↑seed f ∧ Set.EqOn f id ↑seed := by
  rintro ⟨f,r,h⟩
  have z : f 0 = 0 := h (show (0 : M) ∈ seed by decide)
  have o : f 1 = 1 := h (show (1 : M) ∈ seed by decide)
  have all (x : M) : x ∈ plus.gen ↑seed :=
    top _ _ 2 (by rw [(stop plus old.1 new.1).2]; trivial)
  have two := r.prod _ (all 1) _ (all 1)
  rw [o,show plus.mul 1 1 = 2 by decide,show change.mul 1 1 = 2 by decide] at two
  have three := r.prod _ (all 1) _ (all 2)
  rw [o,two,show plus.mul 1 2 = 3 by decide,show change.mul 1 2 = 3 by decide] at three
  have e := r.prod _ (all 3) _ (all 0)
  rw [show plus.mul 3 0 = 3 by decide,three,z] at e
  exact failed ((show plus.mul 3 0 = 3 by decide).trans e)

end Five
end QIso.BatchWalk

