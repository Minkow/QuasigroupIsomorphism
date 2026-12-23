import Quasigroup.SignedDiagonal
import Quasigroup.SignedOpposite

/-! All upper parameters follow by addition from the off-diagonal
root moves and the trace commutator. Rank two suffices for this step. -/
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

open Matrix BlockTest
variable {L N : SpecialLinearGroup I K}

namespace HasRoots
variable (h : HasRoots F true Set.univ) (size : 1 < Fintype.card I)
include h size

theorem upper_pair (i j : I) (x : K) : ∃ g : G, ∀ v : V I K, g • v = up (s.pair i j x) v := by
  rcases eq_or_ne i j with rfl|ne
  · haveI := Fintype.one_lt_card_iff_nontrivial.mp size
    obtain ⟨k,ki⟩ := exists_ne i
    obtain ⟨g,_,_,e⟩ := h.diag rfl (Set.mem_univ i) (Set.mem_univ k) ki.symm neg x
    refine ⟨g,fun z => ?_⟩
    rw [e,Shape.diagonal,up_apply,single_mulVec]
    change (z.1+Pi.single i ((x+mate s pos x)*z.2 i),z.2+0) =
      (z.1+Pi.single i ((x+s.star x)*z.2 i),z.2)
    rw [mate_star,add_zero]
    rfl
  obtain ⟨g,_,e⟩ := h pos pos (.inl rfl) j trivial i trivial ne.symm x
  rw [positive] at e
  exact ⟨g,DFunLike.congr_fun e⟩

theorem upper (X : Matrix I I K) (m : s.Good X) : ∃ g : G, ∀ v : V I K, g • v = up X v := by
  induction m with
  | zero =>
    exact ⟨1,fun z => by rw [one_smul,up_apply,zero_mulVec,add_zero]⟩
  | entry i j x => exact h.upper_pair size i j x
  | add a b u v =>
    obtain ⟨g,e⟩ := u
    obtain ⟨r,t⟩ := v
    refine ⟨g*r,fun z => ?_⟩
    rw [MulAction.mul_smul,t,e,up_apply,up_apply,up_apply,add_mulVec]
    exact Prod.ext (by dsimp only; abel) rfl

end HasRoots

end QIso.Signed
