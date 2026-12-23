import Quasigroup.SignedBase
import Quasigroup.SignedSilence

/-! Concatenating the two signed bases makes membership in the joint
retained subgroup a sift in a single faithful permutation action. -/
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


open Gluing Gluing.Patch
attribute [local instance] Tensor.diagonal
variable {K' : Type t} [Field K'] {I' : Type j} [Fintype I'] [DecidableEq I']
  [DistribMulAction G (V I' K')] {s' : Shape K'}
  {F : Component s I G} {C : Set I} {form : Bool} {H : Subgroup G}
  {F' : Component s' I' G} {form' : Bool} {C' : Set I'}

open Short Sims

def bases (I K I' K' : Type*) [Fintype I] [DecidableEq I] [Field K]
    [Fintype I'] [DecidableEq I'] [Field K'] : List (V I K × V I' K') :=
  (units I K).map (fun v => (v,0)) ++ (units I' K').map (fun v => (0,v))

theorem bases_length :
    (bases I K I' K').length = 2*Fintype.card I + 2*Fintype.card I' := by
  rw [bases,List.length_append,List.length_map,List.length_map,units_length,units_length]

theorem Silent.base (w : Silent F' (V I K))
    (top : F.D ⊔ F'.D = ⊤) : Base (⊤ : Subgroup G) (bases I K I' K') := by
  intro g m fix
  have a : ∀ z ∈ units I K, g • z = z := by
    intro z hz
    exact congrArg Prod.fst (fix (z,0) (List.mem_append_left _
      (List.mem_map.mpr ⟨z,hz,rfl⟩)))
  have b : ∀ z ∈ units I' K', g • z = z := by
    intro z hz
    exact congrArg Prod.snd (fix (0,z) (List.mem_append_right _
      (List.mem_map.mpr ⟨z,hz,rfl⟩)))
  obtain ⟨⟨x,y⟩,e⟩ := combine_onto (w.commute (F := F)) ⟨g,top.symm ▸ m⟩
  change x.val*y.val = g at e
  have i : x.val = 1 := by
    apply F.inj _ x.property
    intro z
    have t := F.on_units a z
    rw [←e,mul_smul,show y.val • z = z from DFunLike.congr_fun (w y.val y.property) z] at t
    exact t
  rw [i,one_mul] at e
  exact F'.inj _ (e ▸ y.property) (F'.on_units b)

variable [Finite K] [Finite K']

theorem HasRoots.member_two (h : HasRoots F form C) (h' : HasRoots F' form' C')
    (w : Silent F' (V I K))
    (top : F.D ⊔ F'.D = ⊤) (g : G) :
    member (bases I K I' K') (Nat.card (V I K × V I' K')) g (h.list++h'.list) = true ↔
      g ∈ F.region form C ⊔ F'.region form' C' := by
  rw [decides le_rfl (w.base top),joined_lists,h.generates,h'.generates]

end QIso.Signed
