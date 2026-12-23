import Quasigroup.MatrixMeetEquation
import Quasigroup.WiringTrim
import Quasigroup.JointDirect

/-! Faithful bases for both the projected pair and the global pair. Only the former has to be a single linear action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
open Wiring
variable {I : Type v} (A : I → Axis.{u}) (B : Axis.{u})

section Product
variable (G : Type w) [Group G] (V : Type z) [AddCommGroup V] [DistribMulAction G V]

def double : DistribMulAction (G × G) (V × V) where
  smul g v := (g.1 • v.1,g.2 • v.2)
  one_smul _ := Prod.ext (one_smul G _) (one_smul G _)
  mul_smul g h _ := Prod.ext (mul_smul g.1 h.1 _) (mul_smul g.2 h.2 _)
  smul_zero g := Prod.ext (smul_zero g.1) (smul_zero g.2)
  smul_add g _ _ := Prod.ext (smul_add g.1 _ _) (smul_add g.2 _ _)

attribute [local instance] double

theorem double_faithful [FaithfulSMul G V] : FaithfulSMul (G × G) (V × V) where
  eq_of_smul_eq_smul h := Prod.ext
    (eq_of_smul_eq_smul (fun x : V => congrArg Prod.fst (h (x,0))))
    (eq_of_smul_eq_smul (fun x : V => congrArg Prod.snd (h (0,x))))
end Product

abbrev Both := Changes A × Changes A
abbrev Globe := Tuple A × Tuple A
abbrev Local := B.V × B.V

theorem faithful : FaithfulSMul (Changes A) (Tuple A) where
  eq_of_smul_eq_smul {g h} e := by
    funext i
    apply AddEquiv.ext
    intro x
    let y : Tuple A := Function.update 0 i x
    have a : g i (y i) = h i (y i) := congrFun (e y) i
    simpa [y] using a

attribute [local instance] double double_faithful faithful

def smallBase := Problem.linearBase B.p (Local B)

theorem smallLength : (smallBase B).length = 2*B.dim := by
  rw [smallBase,Problem.linearBase,List.length_map,List.length_finRange,
    Module.finrank_prod,two_mul]
  rfl

theorem smallOK : Sims.Base (⊤ : Subgroup (Pair B)) (smallBase B) := by
  intro g _ fixed
  exact eq_of_smul_eq_smul fun v : Local B =>
    (Problem.linear_fixes g fixed v).trans (one_smul (Pair B) v).symm

def track (H : Subgroup (Pair B)) : Problem.Track.{u,u} B.p (2*B.dim) H :=
  let T : Problem.Track.{u,u} B.p (2*B.dim) (Pair B) :=
    { Ω := Local B, U := smallBase B, ok := smallOK B
      points := by rw [Local,Nat.card_prod,B.size,two_mul,pow_add]
      length := (smallLength B).le.trans (Problem.Track.room _ _) }
  T.down H

end QIso.MatrixMeet

