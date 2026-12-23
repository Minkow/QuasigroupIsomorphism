import Quasigroup.SignedRootList
import Quasigroup.SignedLastPair

/-! Signed unit vectors form a short faithful base. The field action
on arbitrary scalar multiples follows from the isometry identity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

open Short Sims

def units (I : Type v) [Fintype I] [DecidableEq I] (K : Type u) [Field K] :
    List (V I K) :=
  (Finset.univ : Finset (Side × I)).toList.map (fun t => atom t.1 t.2 1)

theorem units_length : (units I K).length = 2*Fintype.card I := by
  rw [units,List.length_map,Finset.length_toList,Finset.card_univ,Fintype.card_prod]
  rw [show Fintype.card Side = 2 by decide]

theorem Component.on_units (F : Component s I G)
    (fixed : ∀ v ∈ units I K, g • v = v) (v : V I K) : g • v = v := by
  apply rows
  intro d i
  exact (F.iso g).reads (fixed _ (List.mem_map.mpr
    ⟨(opp d,i),Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩)) _

theorem Component.base (full : F.D = ⊤) : Base (⊤ : Subgroup G) (units I K) := by
  intro g m t
  exact F.inj g (full.symm ▸ m) (F.on_units t)

def checkList (U : List (V I K)) (S : List G) [Finite K] (g : G) : Bool :=
  member U (Nat.card (V I K)) g S

theorem HasRoots.member_one [Finite K] (h : HasRoots F form C)
    (full : F.D = ⊤) (g : G) :
    checkList (units I K) h.list g = true ↔ g ∈ F.region form C := by
  rw [checkList,decides le_rfl (Component.base full),h.generates]

end QIso.Signed
