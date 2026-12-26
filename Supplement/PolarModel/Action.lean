import Supplement.PolarModel.Add

/-!
# Action on the first endpoint

First let one pairing vanish. To allow both pairings to be nonzero,
factor the displacement through a fresh plane and evaluate the two
orders of multiplication separately. The reversed product accounts
for the conjugate shape parameter and its sign.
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
namespace Parallel
variable (u : Parallel r R)
include u

theorem simple (h : Arrow O a b) (s : Singular O x) (t : Singular O y) (bx : O.B b x = 0) :
    δ r R a b * entry r R x y = entry r R (O.B a x • b) y := by
  obtain ⟨P,pa,pb,px,py,_⟩ := fresh r.high O [a,b,x,y] (by simp)
  obtain ⟨Q,qa,qb,qx,qy,m,n,_⟩ := fresh r.high O [a,b,x,y,P.u,P.v] (by simp)
  have e : Separate Q P := ⟨m,n⟩
  have g : Gap x y P Q := ⟨⟨px,py⟩,⟨qx,qy⟩,e.flip⟩
  have k : Gap b y P Q := ⟨⟨pb,py⟩,⟨qb,qy⟩,e.flip⟩
  have z := u.kill h (m.left (fst P)) (O.B.flip_zero qa.2) (O.B.flip_zero pa.1)
    (O.B.flip_zero qb.2) (O.B.flip_zero pb.1)
  have j := u.bracket h (px.left s) (O.B.flip_zero pa.2) (O.B.flip_zero pb.2) bx
  rw [u.read s t g,u.read (h.snd.scale _) t (k.scale _),chain,chain,←mul_assoc,←mul_assoc,j,
    add_mul,mul_assoc _ (δ r R a b),z,mul_zero,add_zero]

theorem reverse (h : Arrow O a b) (s : Singular O x) (t : Singular O y) (ax : O.B a x = 0) :
    δ r R a b * entry r R x y = entry r R ((twist O * O.B b x) • a) y := by
  rw [δ_swap r R h,u.simple (h.swap.scale _) s t (by rw [O.B.scale_left,ax,mul_zero]),
    smul_smul,mul_comm (O.B b x)]

theorem forward (h : Arrow O a b) (s : Singular O x) (t : Singular O y)
    (pa : Free P a) (pb : Free P b) (px : Free P x) :
    δ r R P.v b * (δ r R a P.u * entry r R x y) = entry r R (O.B a x • b) y := by
  rw [u.simple (pa.right h.fst) s t px.1,
    u.simple (pb.left h.snd) ((fst P).scale _) t
      (by rw [O.B.scale,O.B.flip_zero pb.1,mul_zero]),O.B.scale,P.vu,mul_one]

theorem backward (h : Arrow O a b) (s : Singular O x) (t : Singular O y)
    (pa : Free P a) (pb : Free P b) (px : Free P x) :
    δ r R a P.u * (δ r R P.v b * entry r R x y) =
      -entry r R ((twist O * O.B b x) • a) y := by
  rw [u.reverse (pb.left h.snd) s t px.2,
    u.reverse (pa.right h.fst) ((snd P).scale _) t
      (by rw [O.B.scale,O.B.flip_zero pa.2,mul_zero]),O.B.scale,P.uv]
  have z : twist O * (twist O * O.B b x * -O.s.η) = -(twist O * O.B b x) := by
    rw [mul_neg,mul_neg,mul_comm (twist O * O.B b x),←mul_assoc,cancel,one_mul]
  rw [z,u.neg h.fst t]

theorem action (h : Arrow O a b) (s : Singular O x) (t : Singular O y) :
    δ r R a b * entry r R x y =
      entry r R (O.B a x • b) y + entry r R ((twist O * O.B b x) • a) y := by
  obtain ⟨P,pa,pb,px,_⟩ := fresh r.high O [a,b,x] (by simp)
  have z := eq_sub_of_add_eq (u.link h pb pa).symm
  rw [z,sub_mul,mul_assoc,mul_assoc,u.forward h s t pa pb px,u.backward h s t pa pb px,
    sub_neg_eq_add]

end Parallel
end QIso.Supplement.PolarModel
