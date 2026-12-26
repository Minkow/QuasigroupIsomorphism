import Supplement.PolarModel.Variation

/-!
# Propagation between totally singular supports

Two temporary hyperbolic planes disjoint from the initial planes
and the target support allow the two roots to change successively.
No transitivity on singular flags is assumed.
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

theorem Separate.arrow (s : Separate P Q) : Arrow O P.u Q.u :=
  ⟨fst P,fst Q,s.1.1⟩

theorem Separate.clear (s : Separate P Q) (t : Separate P L) : Clear P Q.u L.u :=
  ⟨s.1,t.1⟩

theorem flip (u : Arrow O a b) (v : Arrow O x y)
    (i : Away O x a b) (j : Away O y a b) (h : Apart R (r.T x y) (r.T a b)) :
    Apart R (r.T a b) (r.T x y) :=
  h.flip (r.commute v u i.1 i.2 j.1 j.2)

def Parallel (r : Roots π p) (R : G →* Ops V) : Prop :=
  ∀ ⦃a b⦄, Arrow O a b → AllAt r R a b

variable [Finite K] [Finite W]

theorem AllAt.exchange (h : AllAt r R P.u Q.u) (s : Separate P Q)
    (d : Separate L M) (a : Separate L P) (b : Separate L Q)
    (c : Separate M P) (e : Separate M Q) : AllAt r R L.u M.u := by
  have l := (a.clear b).left
  have m := (c.clear e).left
  exact spread d.arrow (a.flip.clear c.flip) (b.flip.clear e.flip) s.flip.1
    (flip s.arrow d.arrow l m (h (fst L) l d.arrow m))

theorem propagate (s : Separate P Q) (h : AllAt r R P.u Q.u) : Parallel r R := by
  intro a b u
  obtain ⟨L,p,q,i,j,m,n,_⟩ := fresh r.high O [P.u,P.v,Q.u,Q.v,a,b] (by simp)
  obtain ⟨M,p',q',i',j',m',n',v,w,_⟩ :=
    fresh r.high O [P.u,P.v,Q.u,Q.v,a,b,L.u,L.v] (by simp)
  have d : Separate M L := ⟨v,w⟩
  have c : Clear L a b := ⟨m,n⟩
  have e : Clear M a b := ⟨m',n'⟩
  have f := h.exchange s d.flip ⟨p,q⟩ ⟨i,j⟩ ⟨p',q'⟩ ⟨i',j'⟩
  have z : Away O a L.u M.u := ⟨O.B.flip_zero m.1,O.B.flip_zero m'.1⟩
  have t : Away O b L.u M.u := ⟨O.B.flip_zero n.1,O.B.flip_zero n'.1⟩
  exact spread u c e d.1 (flip d.flip.arrow u z t (f u.fst z u t))

end QIso.Supplement.PolarModel
