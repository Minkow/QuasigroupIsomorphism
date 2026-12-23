import Quasigroup.JointNoSmallFull
import Quasigroup.JointGraphRank
import Quasigroup.JointAllSmall

/-! The regular-orbit alternative holds for every normal subgroup of
an irreducible group failing the ambient vector test. Quasisimplicity is
unnecessary. The point stabilizer fixes the entire space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open CyclicScan
variable {Q} {H : Subgroup Q.G} {U V : Submodule (ZMod p) Q.X}

open Schreier
variable {x y z : Q.X}


local notation "Lin" => Module.End

theorem MaxHull.image (d : MaxHull H x) (r : Q.Irreducible) (n : H.Normal)
    (pos : 0 < Q.a) {g : H} (fix : g • x = x) (z : Q.X) :
    g • z-z ∈ hull H x := by
  obtain ⟨W,w,t⟩ := (hull_stable (x := x) (H := H)).complement r n pos
  obtain ⟨a,u,b,v,rfl⟩ := decompose t z
  have e : hull H x ⊓ hull H b = ⊥ :=
    bot_unique ((inf_le_inf_left _ (hull_le w v)).trans t.inf_eq_bot.le)
  rw [smul_add,d.fixes e fix,add_sub_add_right_eq_sub]
  exact (hull H x).sub_mem (hull_stable g a u) u

theorem MaxHull.diff (d : MaxHull H x) (r : Q.Irreducible) (n : H.Normal)
    (pos : 0 < Q.a) {g : H} (fix : g • x = x) (z : Q.X) :
    fullHull H (g • z-z) ≤ hull H x := by
  apply full_in_algebra hull_stable
  intro f comm
  rw [map_sub,comm g]
  exact d.image r n pos fix _

theorem MaxHull.regular_modulo_kernel (d : MaxHull H x) (h : NoSplit (⊤ : Subgroup Q.G))
    (r : Q.Irreducible) (n : H.Normal) (pos : 0 < Q.a) (red : Reducible H p Q.X)
    {g : H} (fix : g • x = x) (z : Q.X) : g • z = z := by
  apply sub_eq_zero.mp
  exact full_nonzero h r pos n ((Nat.mul_le_mul_left 4 (Submodule.finrank_mono
    (d.diff r n pos fix z))).trans_lt (h.all_short r n pos red x))

end QIso.Tensor.Problem
