import Quasigroup.PlaneAdmissible
import Quasigroup.UniformSwaps
import Quasigroup.WindowClass

/-! All site hypotheses hold for an epimorphic image of the natural
special linear group. Extra generators may be supplied for larger quotients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {K : Type v} {I : Type u}

namespace PlanarSL
open Matrix BlockTest BlockTest.Standard
variable [Field K] [Fintype I] {p : ℕ} {i j : I}

open Corners Weighted
attribute [local instance] action
variable (K I p) [Fact p.Prime] [CharP K p]

theorem four_action : Uniform.Acts (fourTest (I := I) K p) (quad K p) :=
  ⟨local_effect p,distant p,allowed p⟩

def rectangles (size : 3 ≤ Fintype.card I) : Roots K (fun _ : I => Quad K) (Full K I) :=
  roots p K (J I) (fun i => by
    obtain ⟨k,h,_⟩ := room size i i
    exact ⟨k,h.symm⟩)

theorem enough (size : 3 ≤ Fintype.card I) :
    Covers (fourTest (I := I) K p) := (four_action K I p).covers (rectangles K I p size)

variable {G : Type w} [Group G] {H : Subgroup G} [H.Normal]
    (π : Full K I →* G ⧸ H)

def data (size : 3 ≤ Fintype.card I)
    (gen : Covers (fun i => π (fourTest K p i))) :
    Sites (fun i => π (fourTest K p i)) p where
  planes := (planeSystem K I p).map π
  X i j := π (Uniform.step (rectangles K I p size) i j)
  arrows := (Uniform.arrows (rectangles K I p size) (four_action K I p)).map π
  covers := gen

variable [Finite G] (pg : IsPGroup p H) (spanH : H ≤ ⁅(⊤ : Subgroup G),H⁆)
    {w' b : ℕ} (size : 3 ≤ Fintype.card I)
    (order : Nat.card H ≤ 2^w') (ratio : w'*10 ≤ Fintype.card I ^ 2*b)
include pg spanH size order ratio

theorem class_bound (gen : Covers (fun i => π (fourTest K p i))) :
    Separation.ClassLE H (classCap b) :=
  (data K I p π size gen).estimate Fact.out pg spanH size order ratio

theorem epimorphic (onto : Function.Surjective π) : Separation.ClassLE H (classCap b) :=
  class_bound K I p π pg spanH size order ratio ((enough K I p size).map π onto)

end PlanarSL
end QIso.Planes
