import Quasigroup.SignedPadAction
import Quasigroup.SignedDescent

/-! Faithfulness survives restriction to the retained coordinates
because every omitted atom is fixed pointwise. -/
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

variable {C J B : Set I} {form : Bool}

variable {z v w : V I K}

variable (F : Component s I G) (fix : ∀ g : H, OutsideFixed K C g.val)

theorem pad_faithful :
    letI := reducedAction F fix
    Distinguishes (F.D.subgroupOf H) (V C K) := by
  letI := reducedAction F fix
  intro g m triv
  apply Subtype.ext
  apply F.inj _ m
  refine by_atoms (fun z => g.val • z = z) (smul_zero _) ?_ ?_
  · intro x y a b
    rw [smul_add,a,b]
  intro d i x
  by_cases t : i ∈ C
  · have h := pad_act F fix g (atom d (⟨i,t⟩ : C) x)
    rw [triv,pad_atom] at h
    exact h.symm
  exact fix g d i t x

def Component.retain :
    letI := reducedAction F fix
    Component s C H :=
  letI := reducedAction F fix
  { D := F.D.subgroupOf H
    normal := F.normal.comap H.subtype
    inj := pad_faithful F fix
    iso := pad_isometry F fix }

theorem pad_motion {g : H} {i j : C}
    (a : acts (V I K) g.val = push s d i.val (atom e j.val x)) :
    letI := reducedAction F fix
    acts (V C K) g = push s d i (atom e j x) := by
  letI := reducedAction F fix
  apply AddMonoidHom.ext
  intro y
  apply pad_inj K C
  change pad K C (g • y) = _
  rw [pad_act F fix,pad_push]
  exact DFunLike.congr_fun a _

variable {F}

theorem HasRoots.retain (h : HasRoots F form C) (sub : F.region form C ≤ H)
    (fix : ∀ g : H, OutsideFixed K C g.val) :
    letI := reducedAction F fix
    HasRoots (F.retain fix) form Set.univ := by
  letI := reducedAction F fix
  intro d e q i _ j _ ij x
  have ne : i.val ≠ j.val := fun m => ij (Subtype.ext m)
  obtain ⟨g,m,a⟩ := h _ _ q _ i.property _ j.property ne x
  have n : g ∈ F.generators form C := ⟨m,d,e,_,_,_,q,i.property,j.property,ne,a⟩
  exact ⟨⟨g,sub (Subgroup.subset_closure n)⟩,m,pad_motion F fix a⟩

end QIso.Signed
