import Supplement.PolarModel.Propagation

/-!
# Singular pairs in the recovered chart

A positive axis has its negative partner as dual. In the other
direction the dual must be corrected by minus the shape parameter.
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
variable {P Q L M : Pair O}
variable {R : G →* Ops V} {r : Roots π p}
open BlockTest
variable {n : ℕ} {C : Chart O n} {i j k l : Fin n} {m : 4 < n}
  {f : Matrix.SpecialLinearGroup (Fin n) K →* G}

def plus (C : Chart O n) (i : Fin n) : Pair O :=
  ⟨E C i,F C i,(singE C i).1,(singF C i).1,by rw [FE,if_pos rfl],
    (singE C i).2,(singF C i).2⟩

def minus (C : Chart O n) (j : Fin n) : Pair O :=
  ⟨F C j,(-O.s.η) • E C j,(singF C j).1,((singE C j).scale _).1,by
    rw [O.B.scale_left,O.twist,EF,if_pos rfl,map_neg,neg_mul_neg,cancel],
    (singF C j).2,((singE C j).scale _).2⟩

theorem axes (C : Chart O n) (ij : i ≠ j) : Separate (plus C i) (plus C j) :=
  ⟨⟨EE C i j,(FE C i j).trans (if_neg ij)⟩,(EF C i j).trans (if_neg ij),FF C i j⟩

theorem neg_left (t : Separate (plus C i) Q) : Separate (minus C i) Q := by
  have e (x : W) (u : Free (plus C i) x) : Free (minus C i) x := by
    refine ⟨u.2,?_⟩
    change O.B ((-O.s.η) • E C i) x = 0
    rw [O.B.scale_left,show O.B (E C i) x = 0 from u.1,mul_zero]
  exact ⟨e _ t.1,e _ t.2⟩

theorem root_arrow (C : Chart O n) (ij : i ≠ j) : Arrow O (F C j) (E C i) :=
  (neg_left (axes C ij.symm)).arrow

theorem Matches.root [CharP K p] (h : Matches C m π f) (r : Roots π p) (ij : i ≠ j) :
    r.T (F C j) (E C i) = f (move K ij 1) := by
  have a : Short O (F C j) (E C i) (embed C m (move K ij 1)).val := by
    have w := elementary_step C ij (1 : K)
    rw [one_smul] at w
    exact w
  have inj : Function.Injective (linear C) :=
    (Trim.faithful C).comp (Hyperbolic.levi_injective O.s)
  refine r.eq (root_arrow C ij) ⟨?_,_,h _,a⟩
  rw [←map_pow,show move K ij 1 ^ p = 1 from inj (by
    rw [map_pow,map_one]
    exact congrArg Subtype.val (power p (root_arrow C ij) a)),map_one]

end QIso.Supplement.PolarModel
