import Supplement.PolarModel.Entry

/-!
# Recovering the original displacement

In the reversed product the two factors swap their endpoints.
Reversing the auxiliary hyperbolic pair normalizes the pairing to
one and introduces the minus sign. This argument also works in
characteristic two.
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

def reversePair (P : Pair O) : Pair O where
  u := (-twist O) • P.v
  v := P.u
  uu := ((snd P).scale _).1
  vv := P.uu
  vu := by rw [O.B.scale,P.uv,neg_mul_neg,cancel]
  qu := ((snd P).scale _).2
  qv := P.qu

theorem Free.reverse (h : Free P x) : Free (reversePair P) x :=
  ⟨by change O.B ((-twist O) • P.v) x = 0; rw [O.B.scale_left,h.2,mul_zero],h.1⟩

namespace Parallel
variable (u : Parallel r R)
include u

theorem neg_root (h : Arrow O a b) (c : K) : δ r R a ((-c) • b) = -δ r R a (c • b) := by
  apply eq_neg_of_add_eq_zero_left
  rw [←u.add (h.scale _) (h.scale _)
    (by rw [O.B.scale,O.B.scale_left,h.snd.1,mul_zero,mul_zero]),
    ←add_smul,neg_add_cancel,zero_smul,δ_zero r R h.fst]

theorem reversed (h : Arrow O a b) (pa : Free P a) (pb : Free P b) :
    δ r R a P.u * δ r R P.v b = -double r R (twist O • a) b (reversePair P) := by
  rw [δ_swap r R (pa.right h.fst),δ_swap r R (pb.left h.snd)]
  change _ = -(δ r R P.u (twist O • a) * δ r R b ((-twist O) • P.v))
  rw [u.neg_root (pb.left h.snd).swap,mul_neg,neg_neg]

theorem decomposition [Finite K] [Finite W] (h : Arrow O a b) :
    δ r R a b = entry r R b a + entry r R (twist O • a) b := by
  obtain ⟨P,pa,pb,_⟩ := fresh r.high O [a,b] (by simp)
  have e := u.link h pb pa
  rw [u.reversed h pa pb,←sub_eq_add_neg] at e
  rw [u.shorter h.swap (P := P) ⟨pb,pa⟩,u.shorter (h.swap.scale _).swap
    (P := reversePair P) ⟨pa.reverse.scale _,pb.reverse⟩]
  exact (sub_eq_iff_eq_add.mp e.symm)

end Parallel
end QIso.Supplement.PolarModel
