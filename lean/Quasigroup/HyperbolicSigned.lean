import Quasigroup.HyperbolicSpread
import Quasigroup.SignedSplitFrame
import Quasigroup.SignedDescent
import Quasigroup.SignedMoveAut

/-! Match the off-diagonal signed roots with the intrinsic elementary isometries. No condition on the size or the characteristic is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
open Signed Detection Matrix
variable [DecidableEq I] {i j : I}

theorem atom_null (s : Shape K) (d : Side) (i : I) (a : K) : Null s (atom d i a) := by
  cases d
  · exact null_high _ (Pi.single i a)
  exact null_low _ (Pi.single i a)

theorem atom_flat (s : Shape K) (d e : Side) (ij : i ≠ j) (a : K) :
    Flat s (atom d i 1) (atom e j a) := by
  refine ⟨atom_null _ _ _ _,atom_null _ _ _ _,?_⟩
  rw [atom_left]
  change 1 * s.σ (sign s d * row (opp d) i (atom e j a)) = 0
  rw [row_away _ _ ij,mul_zero,map_zero,mul_zero]

theorem atom_move (s : Shape K) (d e : Side) (i j : I) (a : K) (z : V I K) :
    move s (atom d i 1) (atom e j a) z = push s d i (atom e j a) z := by
  rw [move,atom_left,one_mul,s.invol,atom_right,neg_neg,atom_smul,atom_smul,mul_one,
    paired_move,add_right_comm,mul_comm (twin s d i z)]

theorem signed_mem (s : Shape K) (d e : Side) (ij : i ≠ j) (a : K) :
    moveAut s d e ij a ∈ elementaryGroup s I := by
  have h : (atom_flat s d e ij a).aut = moveAut s d e ij a :=
    LinearEquiv.ext (atom_move s d e i j a)
  rw [←h]
  exact Flat.basic _

omit [DecidableEq I] in
def concrete (s : Shape K) (I : Type v) [Fintype I] :
    Component s I (elementaryGroup s I) where
  D := ⊤
  normal := inferInstance
  inj _ _ e := Subtype.ext (LinearEquiv.ext e)
  iso g := (safe g.property).form

theorem has_roots (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I] :
    HasRoots (concrete s I) true Set.univ := by
  intro d e _ i _ j _ ij a
  exact ⟨⟨_,signed_mem s d e ij a⟩,Subgroup.mem_top _,AddMonoidHom.ext fun _ => rfl⟩

end QIso.Hyperbolic

