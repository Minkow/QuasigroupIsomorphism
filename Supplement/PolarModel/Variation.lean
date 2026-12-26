import Supplement.PolarModel.Planes

/-!
# Varying one end of a lifted root

Fix a second root supported on a,b. If a displacement vanishes
after that root, taking a commutator with an element centralizing
the second root preserves the vanishing. Two such commutators let
us replace any endpoint with an available dual, even by a dependent
vector.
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

def Away (O : Model K W) (x a b : W) : Prop := O.B x a = 0 ∧ O.B x b = 0

def Clear (P : Pair O) (a b : W) : Prop := Free P a ∧ Free P b

theorem Clear.left (m : Clear P a b) : Away O P.u a b := ⟨m.1.1,m.2.1⟩
theorem Clear.right (m : Clear P a b) : Away O P.v a b := ⟨m.1.2,m.2.2⟩
theorem Clear.turn (m : Clear P a b) : Clear (turn P) a b := ⟨m.1.turn,m.2.turn⟩

def Reaches (r : Roots π p) (R : G →* Ops V) (a b x : W) : Prop :=
  ∀ ⦃y⦄, Arrow O x y → Away O y a b → Apart R (r.T x y) (r.T a b)

def AllAt (r : Roots π p) (R : G →* Ops V) (a b : W) : Prop :=
  ∀ ⦃x⦄, Singular O x → Away O x a b → Reaches r R a b x

theorem replace (u : Arrow O a b) (s : Singular O x)
    (q : Free Q x) (m : Clear Q a b) (h : Apart R (r.T x Q.u) (r.T a b))
    (v : Arrow O x y) (t : Away O y a b) (l : Free Q y) :
    Apart R (r.T x y) (r.T a b) := by
  have k := h.left (r.commute (l.left v.snd) u m.right.1 m.right.2 t.1 t.2)
  rwa [r.bracket (l.left v.snd) (q.right s) q.2 v.swap.orth (O.B.flip_zero l.1),Q.vu,one_smul] at k

variable [Finite K] [Finite W]

theorem vary (u : Arrow O a b) (s : Singular O x)
    (q : Free Q x) (m : Clear Q a b) (h : Apart R (r.T x Q.u) (r.T a b)) :
    Reaches r R a b x := by
  intro y v t
  obtain ⟨P,l,k,i,j,e,f,_⟩ := fresh r.high O [Q.u,Q.v,a,b,x,y] (by simp)
  have w : Separate Q P := Separate.flip ⟨l,k⟩
  have b' : Clear P a b := ⟨i,j⟩
  have z := replace u s q m h (e.right s) b'.left w.1
  exact replace u s e b' z v t f

theorem Reaches.change (h : Reaches r R a b P.u)
    (u : Arrow O a b) (k : Clear P a b) (s : Singular O x)
    (f : Free P x) (t : Away O x a b) : Reaches r R a b x := by
  have w : Arrow O P.u x := ⟨fst P,s,f.1⟩
  have z := h w t
  rw [r.swap w] at z
  exact vary u s f.turn k.turn z

theorem spread (u : Arrow O a b) (l : Clear P a b) (m : Clear Q a b)
    (s : Free Q P.u) (h : Apart R (r.T P.u Q.u) (r.T a b)) :
    AllAt r R a b := by
  intro x n e
  obtain ⟨L,y,z,i,j,k,_⟩ := fresh r.high O [P.u,P.v,a,b,x] (by simp)
  have d : Separate P L := Separate.flip ⟨y,z⟩
  have c : Clear L a b := ⟨i,j⟩
  have v := vary u (fst P) s m h
  exact (v.change u l (fst L) d.1 c.left).change u c n k e

end QIso.Supplement.PolarModel
