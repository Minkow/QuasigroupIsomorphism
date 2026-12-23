import Quasigroup.SignedRegion
import Quasigroup.ParaQuadratic

/-! Every permitted root with distinct endpoints preserves the split
quadratic form in skew type. This is checked separately from its polarization. -/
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

theorem singular_atom (d : Side) (i : I) (x : K) : singular (atom d i x) = 0 := by
  cases d
  · exact dotProduct_zero _
  exact zero_dotProduct _

theorem singular_add (v : V I K) (d : Side) (i : I) (x : K) :
    singular (v+atom d i x) = singular v + x * row (opp d) i v := by
  cases d
  · change (v.1+Pi.single i x) ⬝ᵥ (v.2+0) = _ + x*v.2 i
    rw [add_zero,add_dotProduct,single_dotProduct]
    rfl
  change (v.1+0) ⬝ᵥ (v.2+Pi.single i x) = _ + x*v.1 i
  rw [add_zero,dotProduct_add,dotProduct_single,mul_comm x]
  rfl

theorem sign_skew (sk : s.Skew) (d : Side) : sign s d = 1 := by
  cases d
  · rfl
  change -s.σ s.η = 1
  rw [sk.identity,sk.eta,neg_neg]

theorem weight_skew (sk : s.Skew) (d : Side) (x : K) : weight s d x = -x := by
  cases d
  · exact sk.negative x
  change -s.σ x = -x
  rw [sk.identity]

theorem singular_move (sk : s.Skew) (d e : Side) (ij : i ≠ j) (x : K) (z : V I K) :
    singular (push s d i (atom e j x) z) = singular z := by
  rw [push_atom,singular_add,singular_add,map_add,row_away _ _ ij.symm,
    weight_skew sk,sign_skew sk]
  ring

theorem Component.quadratic (F : Component s I G) (m : g ∈ F.region form J) (sk : s.Skew)
    (z : V I K) : singular (g • z) = singular z := by
  unfold Component.region at m
  induction m using Subgroup.closure_induction generalizing z with
  | mem g h =>
    obtain ⟨_,d,e,i,j,x,_,_,_,ne,t⟩ := h
    change Parabolic.singular (acts (V I K) g z) = _
    rw [t,singular_move sk _ _ ne]
  | one => rw [one_smul]
  | mul _ _ _ _ a b => rw [mul_smul,a,b]
  | inv g _ h => simpa only [smul_inv_smul] using (h (g⁻¹ • z)).symm


end QIso.Signed
