import Quasigroup.ProjectiveInput

/-! Incidence lemmas on a finite simple set. A line through two equal points contains just that point. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

structure Space where
  X : Type
  [dec : DecidableEq X]
  [fin : Fintype X]
  R : Rank X
  law : PointSpace R univ

attribute [instance] Space.dec Space.fin

variable {P : Space} {a b c d e f g u v x y z : P.X} {S T : Finset P.X}

def On (a b c : P.X) := P.R.Has {a,b} c

theorem live (x : P.X) : ¬P.R.Has ∅ x := P.law.live x (mem_univ _)

theorem single : P.R.Has {a} b ↔ a = b := by
  refine ⟨P.law.simple a (mem_univ _) b (mem_univ _),?_⟩
  rintro rfl
  exact P.R.member (by simp)

theorem apart (n : a ≠ b) : P.R.Apart ∅ a b := ⟨live a,mt single.mp n⟩

theorem other (n : a ≠ b) : ∃ c, On a b c ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨c,_,t⟩ := P.law.third a (mem_univ _) b (mem_univ _) n
  exact ⟨c,t.on,mt single.mpr t.first,mt single.mpr t.second⟩

@[simp] theorem on_left : On a b a := P.R.member (by simp)
@[simp] theorem on_right : On a b b := P.R.member (by simp)

@[simp] theorem on_self : On a a b ↔ a = b := by simp [On,single]

theorem On.swap (h : On a b c) : On b a c := by rwa [On,pair_comm]

theorem On.turn (h : On a b c) (n : b ≠ c) : On c b a :=
  Has.exchange h (mt single.mp n)

theorem On.spin (h : On a b c) (n : a ≠ c) : On a c b :=
  (h.swap.turn n).swap

theorem On.join (h : On a b c) (x : P.R.Has S a) (y : P.R.Has S b) :
    P.R.Has S c := Has.replace h (by simpa using And.intro x y)

theorem On.sub (h : On a b c) (x : On d e a) (y : On d e b) : On d e c :=
  h.join x y

theorem On.change (h : On a b c) (n : d ≠ e) (x : On a b d) (y : On a b e) :
    On d e c := by
  have ne : a ≠ b := by
    rintro rfl
    exact n ((on_self.mp x).symm.trans (on_self.mp y))
  exact (line_unique (apart ne) (apart n) x y).mp h

theorem unique_meet (off : ¬ On a b c) (x : On a b u) (y : On a b v)
    (h : On c d u) (k : On c d v) : u = v := by
  by_contra n
  exact off ((on_left.change n h k).sub x y)

theorem plane (n : a ≠ b) (m : c ≠ d) (h : P.R.r {a,b,c,d} ≤ 3) :
    ∃ e, On a b e ∧ On c d e := by
  obtain ⟨e,_,t⟩ := P.law.plane a (mem_univ _) b (mem_univ _) c (mem_univ _) d
    (mem_univ _) n m h
  exact ⟨e,t⟩

end QIso.Geometry.Synthetic

