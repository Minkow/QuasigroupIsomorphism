import Quasigroup.FrameMoveProject
import Quasigroup.PrimaryBudget

/-! Appending one conjugated projector equation per source occurrence forces the solution into the original move group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}
open Assembly Palette
variable {m n d T : ℕ} (e₀ : Move s t) (L : Constraints s t)

def conjugate (P : Cell s →+ Cell s) : Cell t →+ Cell t :=
  Cluster.act e₀.act e₀.act P

def named (i : Focus s) : Condition (Cell s) (Cell t) :=
  .linear (projection i) (conjugate e₀ (projection i))

def augment := L ++ (slots s).map (named e₀)

theorem length_augment : (augment e₀ L).length = L.length+s.length := by
  rw [augment,List.length_append,List.length_map,length_slots]

theorem tests (a : AddAut (Cell s)) (i : Focus s) :
    Coarse (a.trans e₀.act) (named e₀ i) ↔
      ∀ x, a (projection i x) = projection i (a x) := by
  change (∀ x, e₀.act (a (projection i x)) =
    Cluster.act e₀.act e₀.act (projection i) (e₀.act (a x))) ↔ _
  exact forall_congr' fun x => by rw [Cluster.square,e₀.act.injective.eq_iff]

theorem enlarged (a : AddAut (Cell s)) :
    Loose (a.trans e₀.act) (augment e₀ L) ↔ Loose (a.trans e₀.act) L ∧ respects a := by
  constructor
  · intro h
    refine ⟨fun c k => h _ (List.mem_append_left _ k),fun i => (tests e₀ a i).mp ?_⟩
    exact h _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,indices i,rfl⟩))
  rintro ⟨v,q⟩ c m
  rcases List.mem_append.mp m with p|p
  · exact v c p
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp p
  exact (tests e₀ a i).mpr (q i)

theorem contained (a : AddAut (Cell s)) (h : Loose (a.trans e₀.act) (augment e₀ L)) :
    a ∈ (action s).range := in_range ((enlarged e₀ L a).mp h).2

theorem represented (g : Move s s) :
    Loose ((action s g).trans e₀.act) (augment e₀ L) ↔ Loose (e₀.based g).act L := by
  rw [enlarged,and_iff_left (respects_move g)]
  have e : (e₀.based g).act = (action s g).trans e₀.act := AddEquiv.ext (e₀.at_base g)
  rw [e]

end QIso.Plot.Move

