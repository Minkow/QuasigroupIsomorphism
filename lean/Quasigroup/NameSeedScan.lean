import Quasigroup.NameRoundsSolve
import Quasigroup.OutlineEvaluate
import Quasigroup.SweepLoad

/-! Invert a finite injection on its displayed image by one pass over its source list. This will be used to read the old root map from the stored point permutation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000

section
variable {I J : Type u} [Fintype I] [DecidableEq J] (f : I → J)
def find (x : J) := (Finset.univ : Finset I).toList.find? (fun i => decide (f i = x))

theorem success (x : J) (q : ∃ i, f i = x) : (find f x).isSome = true := by
  obtain ⟨i,rfl⟩ := q
  exact List.find?_isSome.mpr ⟨i,by simp,by simp⟩

def inverse (x : J) (q : ∃ i, f i = x) := (find f x).get (success f x q)

theorem recovered (x : J) (q : ∃ i, f i = x) : f (inverse f x q) = x := by
  have e : find f x = some (inverse f x q) := (Option.some_get _).symm
  unfold find at e
  have a := List.find?_some e
  exact of_decide_eq_true a

def identifyRoot (inj : Function.Injective f) (all : Function.Surjective f) : I ≃ J where
  toFun := f
  invFun x := inverse f x (all x)
  left_inv i := inj (recovered f (f i) _)
  right_inv j := recovered f j _
end

end QIso.NameSeed

