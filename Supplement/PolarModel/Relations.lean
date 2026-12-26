import Supplement.PolarModel.Roots
import Supplement.PolarPair.Transport

/-!
# Relations on the lifted roots

All identities hold in the given cover. Conjugation first descends
to the known model. Uniqueness then removes the possible scalar
error, also for sums on totally singular subspaces.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting Moving
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {g h : G}
  {s t : Recognition.Derived O}

namespace Roots
variable (r : Roots π p)
include r

theorem eq (u : Arrow O x y) (v : Above π p x y g) : r.T x y = g :=
  Above.unique r.cover (r.spec u) v

theorem zero (u : Singular O x) : r.T x 0 = 1 := by
  refine r.eq ⟨u,origin O,O.B.zero_right _⟩ ⟨one_pow _,1,by rw [map_one,map_one],?_⟩
  intro z
  rw [step_null,add_zero]
  rfl

theorem swap (u : Arrow O x y) : r.T x y = r.T y (twist O • x) := by
  obtain ⟨a,b,c⟩ := (r.spec u).rep
  exact (r.eq (u.swap.scale _) ⟨(r.spec u).tors,a,b,c.swap⟩).symm

theorem conj (u : Arrow O x y) (e : π g = project O s) :
    g * r.T x y * g⁻¹ = r.T (s.val x) (s.val y) := by
  obtain ⟨a,b,c⟩ := (r.spec u).rep
  refine (r.eq (u.image s) ⟨?_,s*a*s⁻¹,?_,c.conj (inside O s.property)⟩).symm
  · exact (map_pow (MulAut.conj g) _ _).symm.trans
      ((congrArg (MulAut.conj g) (r.spec u).tors).trans (map_one _))
  rw [map_mul,map_mul,map_inv,e,b,map_mul,map_mul,map_inv]

theorem commute (u : Arrow O a b) (v : Arrow O x y)
    (ax : O.B a x = 0) (ay : O.B a y = 0) (bx : O.B b x = 0) (by' : O.B b y = 0) :
    Commute (r.T a b) (r.T x y) := by
  obtain ⟨s,e,t⟩ := (r.spec u).rep
  apply mul_inv_eq_iff_eq_mul.mp
  rw [r.conj v e,t.slide.fixes ax bx,t.slide.fixes ay by']

theorem sum (u : Arrow O x y) (v : Arrow O x z) (yz : O.B y z = 0) :
    r.T x (y+z) = r.T x y * r.T x z := by
  obtain ⟨s,e,t⟩ := (r.spec u).rep
  obtain ⟨s',e',t'⟩ := (r.spec v).rep
  refine r.eq (u.add v yz) ⟨?_,s*s',?_,t.mul t' u.fst u.orth v.orth yz⟩
  · rw [(r.commute u v u.fst.1 v.orth u.swap.orth yz).mul_pow,
      (r.spec u).tors,(r.spec v).tors,one_mul]
  rw [map_mul,e,e',map_mul]

theorem bracket (u : Arrow O a b) (v : Arrow O y x)
    (ay : O.B a y = 0) (by' : O.B b y = 0) (bx : O.B b x = 0) :
    ⁅r.T a b,r.T y x⁆ = r.T y (O.B a x • b) := by
  obtain ⟨s,e,t⟩ := (r.spec u).rep
  have w : Arrow O y b := ⟨v.fst,u.snd,O.B.flip_zero by'⟩
  have m : s.val x = O.B a x • b + x := by
    rw [t,Recognition.step,bx,mul_zero,zero_smul,add_zero,add_comm]
  rw [commutatorElement_def,r.conj v e,t.slide.fixes ay by',m,
    r.sum (w.scale _) v (by rw [O.B.scale_left,bx,mul_zero]),mul_inv_cancel_right]

end Roots
end QIso.Supplement.PolarModel
