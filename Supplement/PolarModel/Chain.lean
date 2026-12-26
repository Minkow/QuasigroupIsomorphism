import Supplement.PolarModel.Differences

/-!
# A product of three shears

For perpendicular endpoints the product contracts on either side.
This gives independence of the intermediate plane for products of
length two. A common spare plane removes the condition that the
two choices be perpendicular to each other.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting
open Moving (Quasi)
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {g h : G}
  {s t : Recognition.Derived O}
variable {P Q L M : Pair O}
variable {R : G →* Ops V} {r : Roots π p}

def double (r : Roots π p) (R : G →* Ops V) (x y : W) (P : Pair O) :=
  δ r R P.v x * δ r R y P.u

def chain (r : Roots π p) (R : G →* Ops V) (x y : W) (P Q : Pair O) :=
  δ r R P.v x * δ r R Q.v P.u * δ r R y Q.u

structure Gap (x y : W) (P Q : Pair O) : Prop where
  left : Clear P x y
  right : Clear Q x y
  sep : Separate P Q

namespace Parallel
variable (u : Parallel r R)
include u

theorem across (s : Arrow O x y) (g : Gap x y P Q) :
    δ r R P.v x * δ r R y Q.u = 0 :=
  u.kill (g.left.1.left s.fst) (g.right.2.right s.snd)
    g.left.2.2 g.sep.1.2 s.orth (O.B.flip_zero g.right.1.1)

theorem contract_left (s : Arrow O x y) (g : Gap x y P Q) :
    chain r R x y P Q = double r R x y Q := by
  have e := u.link (g.right.1.left s.fst) g.left.1 g.sep.2
  rw [chain,e,add_mul,mul_assoc _ (δ r R P.v x),u.across s g,mul_zero,add_zero]
  rfl

theorem contract_right (s : Arrow O x y) (g : Gap x y P Q) :
    chain r R x y P Q = double r R x y P := by
  have e := u.link (g.left.2.right s.snd) g.sep.flip.1 g.right.2
  rw [chain,mul_assoc,e,mul_add,←mul_assoc _ (δ r R y Q.u),u.across s g,zero_mul,add_zero]
  rfl

theorem contract (s : Arrow O x y) (g : Gap x y P Q) :
    double r R x y P = double r R x y Q :=
  (u.contract_right s g).symm.trans (u.contract_left s g)

variable [Finite K] [Finite W]

theorem change_plane (s : Arrow O x y) (l : Clear P x y) (m : Clear Q x y) :
    double r R x y P = double r R x y Q := by
  obtain ⟨L,c,d,e,f,a,b,_⟩ := fresh r.high O [x,y,P.u,P.v,Q.u,Q.v] (by simp)
  exact (u.contract s (Q := L) ⟨l,⟨c,d⟩,Separate.flip ⟨e,f⟩⟩).trans
    (u.contract s ⟨⟨c,d⟩,m,a,b⟩)

end Parallel
end QIso.Supplement.PolarModel
