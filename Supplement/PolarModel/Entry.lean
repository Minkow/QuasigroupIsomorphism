import Supplement.PolarModel.Chain

/-!
# Matrix coefficients on the singular cone

The two endpoint vectors may pair nontrivially. Changing one
intermediate plane at a time only involves products with
perpendicular endpoints. This defines a coefficient independently
of either plane.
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
variable [Finite K] [Finite W]

theorem gap (hi : 35 < finrank K W) (O : Model K W) (x y : W) : ∃ P Q : Pair O, Gap x y P Q := by
  obtain ⟨P,l,m,_⟩ := fresh hi O [x,y] (by simp)
  obtain ⟨Q,i,j,a,b,_⟩ := fresh hi O [x,y,P.u,P.v] (by simp)
  exact ⟨P,Q,⟨l,m⟩,⟨i,j⟩,Separate.flip ⟨a,b⟩⟩

def entry (r : Roots π p) (R : G →* Ops V) (x y : W) :=
  let h := gap r.high O x y
  chain r R x y h.choose h.choose_spec.choose

namespace Parallel
variable (u : Parallel r R)
include u

theorem left (s : Singular O x) (a : Gap x y P Q) (b : Gap x y L Q) :
    chain r R x y P Q = chain r R x y L Q := by
  have e := u.change_plane (a.right.1.left s).swap
    (P := P) (Q := L) ⟨a.left.1,a.sep.2⟩ ⟨b.left.1,b.sep.2⟩
  exact congrArg (· * δ r R y Q.u) e

theorem right (t : Singular O y) (a : Gap x y P Q) (b : Gap x y P M) :
    chain r R x y P Q = chain r R x y P M := by
  have e := u.change_plane (a.left.2.right t).swap
    (P := Q) (Q := M) ⟨a.sep.flip.1,a.right.2⟩ ⟨b.sep.flip.1,b.right.2⟩
  rw [chain,chain,mul_assoc,mul_assoc]
  exact congrArg (δ r R P.v x * ·) e

theorem change (s : Singular O x) (t : Singular O y) (a : Gap x y P Q) (b : Gap x y L M) :
    chain r R x y P Q = chain r R x y L M := by
  obtain ⟨N,l,k,i,j,f,g,_⟩ := fresh r.high O [x,y,Q.u,Q.v,M.u,M.v] (by simp)
  have d : Gap x y N Q := ⟨⟨l,k⟩,a.right,i,j⟩
  have e : Gap x y N M := ⟨⟨l,k⟩,b.right,f,g⟩
  exact (u.left s a d).trans ((u.right t d e).trans (u.left s e b))

theorem read (s : Singular O x) (t : Singular O y) (a : Gap x y P Q) :
    entry r R x y = chain r R x y P Q :=
  u.change s t (gap r.high O x y).choose_spec.choose_spec a

theorem shorter (s : Arrow O x y) (h : Clear P x y) :
    entry r R x y = double r R x y P := by
  obtain ⟨Q,i,j,a,b,_⟩ := fresh r.high O [x,y,P.u,P.v] (by simp)
  have g : Gap x y P Q := ⟨h,⟨i,j⟩,Separate.flip ⟨a,b⟩⟩
  exact (u.read s.fst s.snd g).trans (u.contract_right s g)

end Parallel
end QIso.Supplement.PolarModel
