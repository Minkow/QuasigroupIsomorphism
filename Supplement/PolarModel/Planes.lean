import Supplement.PolarModel.Relations
import Supplement.SparePlane

/-!
# Auxiliary hyperbolic planes

The spanning list may contain repetitions or dependent entries.
The sole dimension test is the length bound in the spare-plane lemma.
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

theorem fst (P : Pair O) : Singular O P.u := ⟨P.uu,P.qu⟩
theorem snd (P : Pair O) : Singular O P.v := ⟨P.vv,P.qv⟩

def Free (P : Pair O) (x : W) : Prop := O.B P.u x = 0 ∧ O.B P.v x = 0
def Separate (P Q : Pair O) : Prop := Free P Q.u ∧ Free P Q.v

theorem Separate.flip (h : Separate P Q) : Separate Q P :=
  ⟨⟨O.B.flip_zero h.1.1,O.B.flip_zero h.2.1⟩,O.B.flip_zero h.1.2,O.B.flip_zero h.2.2⟩

theorem Free.scale (h : Free P x) (t : K) : Free P (t • x) :=
  ⟨by rw [O.B.scale,h.1,mul_zero],by rw [O.B.scale,h.2,mul_zero]⟩

theorem Free.left (u : Free P x) (s : Singular O x) : Arrow O P.v x :=
  ⟨snd P,s,u.2⟩

theorem Free.right (u : Free P x) (s : Singular O x) : Arrow O x P.u :=
  ⟨s,fst P,O.B.flip_zero u.1⟩

def turn (P : Pair O) : Pair O where
  u := twist O • P.u
  v := twist O • P.v
  uu := ((fst P).scale _).1
  vv := ((snd P).scale _).1
  vu := by
    rw [O.B.scale,O.B.scale_left,P.vu,mul_one,O.twist,O.s.invol,cancel]
  qu := ((fst P).scale _).2
  qv := ((snd P).scale _).2

theorem Free.turn (h : Free P x) : Free (turn P) x :=
  ⟨by change O.B (twist O • P.u) x = 0; rw [O.B.scale_left,h.1,mul_zero],
   by change O.B (twist O • P.v) x = 0; rw [O.B.scale_left,h.2,mul_zero]⟩

def Distant (P : Pair O) : List W → Prop
  | [] => True
  | x :: l => Free P x ∧ Distant P l

theorem fresh [Finite K] [Finite W] (hi : 35 < finrank K W) (O : Model K W)
    (l : List W) (room : l.length ≤ 15) : ∃ P : Pair O, Distant P l := by
  let U := Submodule.span K (l.toFinset : Set W)
  have dim : finrank K U ≤ 15 :=
    (finrank_span_finset_le_card l.toFinset).trans (l.toFinset_card_le.trans room)
  obtain ⟨P,u,v⟩ := Isometry.spare O U (by omega)
  have e (x : W) (h : x ∈ l) : Free P x := by
    have m : x ∈ U := Submodule.subset_span (List.mem_toFinset.mpr h)
    exact ⟨u _ m,v _ m⟩
  refine ⟨P,?_⟩
  clear u v dim U room
  induction l with
  | nil => exact True.intro
  | cons x xs ih => exact ⟨e x (by simp),ih (fun y a => e y (by simp [a]))⟩

end QIso.Supplement.PolarModel
