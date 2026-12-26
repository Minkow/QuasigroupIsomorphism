import Supplement.PolarModel.Restriction

/-!
# The additive displacement relations

When the commutator is supported on directions perpendicular to
both factors, it absorbs each on its right. Thus no terms of degree
three survive in the operator commutator.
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

theorem absorb (e : Apart R g h) : diff R g * R h = diff R g := by
  change diff R g * (R h-1) = 0 at e
  rwa [mul_sub,mul_one,sub_eq_zero] at e

theorem difference (a : Apart R g h) : diff R (g*h) = diff R g + diff R h := by
  have e := absorb a
  unfold diff at e ⊢
  rw [sub_mul,one_mul] at e
  rw [map_mul,←e]
  abel

theorem bracket_diff (a : Apart R ⁅g,h⁆ g) (b : Apart R ⁅g,h⁆ h) :
    diff R g * diff R h = diff R ⁅g,h⁆ + diff R h * diff R g := by
  have t : g*h = ⁅g,h⁆*h*g := by rw [commutatorElement_def]; group
  have z : R g * R h = diff R ⁅g,h⁆ + R h * R g := by
    rw [←map_mul,t,map_mul,map_mul,
      show R ⁅g,h⁆ = diff R ⁅g,h⁆ + 1 from (sub_add_cancel _ _).symm,
      add_mul,one_mul,absorb b,add_mul,absorb a]
  unfold diff at z ⊢
  rw [sub_mul,mul_sub,one_mul,mul_one,sub_mul,mul_sub,one_mul,mul_one,z]
  abel

def δ (r : Roots π p) (R : G →* Ops V) (x y : W) := diff R (r.T x y)

theorem δ_swap (r : Roots π p) (R : G →* Ops V) (a : Arrow O x y) :
    δ r R x y = δ r R y (twist O • x) := by rw [δ,r.swap a]; rfl

theorem δ_zero (r : Roots π p) (R : G →* Ops V) (s : Singular O x) :
    δ r R x 0 = 0 := by rw [δ,diff,r.zero s,map_one,sub_self]

namespace Parallel
variable (u : Parallel r R)
include u

theorem kill (s : Arrow O a b) (t : Arrow O x y)
    (ax : O.B a x = 0) (ay : O.B a y = 0) (bx : O.B b x = 0) (by' : O.B b y = 0) :
    δ r R a b * δ r R x y = 0 :=
  u t s.fst ⟨ax,ay⟩ s ⟨bx,by'⟩

theorem add (s : Arrow O x y) (t : Arrow O x z) (e : O.B y z = 0) :
    δ r R x (y+z) = δ r R x y + δ r R x z := by
  rw [δ,r.sum s t e]
  exact difference (u t s.fst ⟨s.fst.1,t.orth⟩ s ⟨s.swap.orth,e⟩)

theorem bracket (s : Arrow O a b) (t : Arrow O y x)
    (ay : O.B a y = 0) (by' : O.B b y = 0) (bx : O.B b x = 0) :
    δ r R a b * δ r R y x = δ r R y (O.B a x • b) + δ r R y x * δ r R a b := by
  have v : Arrow O y b := ⟨t.fst,s.snd,O.B.flip_zero by'⟩
  have k {z : W} (h : O.B b z = 0) : O.B (O.B a x • b) z = 0 := by
    rw [O.B.scale_left,h,mul_zero]
  unfold δ
  rw [←r.bracket s t ay by' bx]
  apply bracket_diff
  · rw [r.bracket s t ay by' bx]
    exact u s t.fst ⟨O.B.flip_zero ay,v.orth⟩ (v.scale _) ⟨k s.swap.orth,k s.snd.1⟩
  rw [r.bracket s t ay by' bx]
  exact u t t.fst ⟨t.fst.1,t.orth⟩ (v.scale _) ⟨k by',k bx⟩

theorem link (t : Arrow O y x) (px : Free P x) (py : Free P y) :
    δ r R P.v x * δ r R y P.u = δ r R y x + δ r R y P.u * δ r R P.v x := by
  rw [u.bracket (px.left t.snd) (py.right t.fst) py.2 t.swap.orth (O.B.flip_zero px.1),
    P.vu,one_smul]

end Parallel
end QIso.Supplement.PolarModel
