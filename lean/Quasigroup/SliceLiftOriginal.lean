import Quasigroup.SliceLiftInternal
import Quasigroup.SliceLiftBackRange
import Quasigroup.SliceLiftPolicy

/-! Record the tests without enlarging the group on which the solver operates. In particular the designated slot is retained even in the internal central extension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Subgroup InnerLayer
universe u
variable {G : Type u} [Group G] {ι : Type u} {W C : ι → Type u}
    [∀ i, Group (C i)] [∀ i, Group (W i)] {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    {pn : ι → ℕ} {a b p : ℕ}
set_option maxHeartbeats 960000

open Separation.Cover Tensor
namespace Chart
variable [Finite G] [Fintype ι] [IsSolvable π.ker] (v : Chart π pn a b)
    (large : 256*(b+1)^3 < a) [Fact p.Prime]
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 164000
def data (i : ι) := Classical.choice (v.atlas.factors i)

def recipe (p : ℕ) [Fact p.Prime] := menu v.data large v.atlas p

def atRow (s : Fin 3 → Match pn p) (j : Fin 3) : component π a (index s j) :=
  returnTo (z := roof π a) v.full v.central_perfect _ _
    ⟨((v.recipe large p).covered s).t j,((v.recipe large p).covered s).pos j⟩

def family (s : Fin 3 → Match pn p) (j : Fin 3) := (v.atRow large s j).val

theorem upstairs (s : Fin 3 → Match pn p) (j : Fin 3) :
    QuotientGroup.mk' (part (localRead π a (index s j))) (v.atRow large s j) =
      slot v.data large (index s j) (s j).property (letter p a j) := by
  let u := ((v.recipe large p).covered s)
  let x : localGroup π (roof π a) (index s j) := ⟨u.t j,u.pos j⟩
  have h := graph (z := roof π a) (n := a) (i := index s j) v.full v.central_perfect
    (QuotientGroup.mk' (part (localRead π a (index s j)))) (fun _ => rfl) (central _)
  refine (DFunLike.congr_fun h x).trans ?_
  change up π (roof π a) (u.t j) (index s j) = _
  rw [u.at_slot]
  exact on_axis _ _ (index s) (first a) j (s j).property

theorem original (s : Fin 3 → Match pn p) :
    (∀ j, v.family large s j ∈ component π a (index s j)) ∧
    (∀ i j, Commute (v.family large s i) (v.family large s j)) ∧
    (∀ j, v.family large s j ^ period p = 1) ∧
    Cross.Screen.{u,u} (v.family large s) p a := by
  let u := (v.recipe large p).covered s
  refine ⟨fun j => (v.atRow large s j).property,
    fun i j => (u.comm i j).map (back π (roof π a)),fun j => ?_,u.test⟩
  change (back π (roof π a) (u.t j)) ^ period p = 1
  rw [←map_pow,u.order,map_one]

end Chart

end QIso.SliceLift

