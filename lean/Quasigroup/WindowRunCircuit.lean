import Quasigroup.WindowRunFresh
import Quasigroup.WindowRunArrange
import Quasigroup.WindowRunSelect

/-! A bounded equality decision from ranks of atoms and cycle edges. The empty cycle succeeds by definition. The greedy lift uses the alphabet only, without a basis or a global coordinate system. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Geometry Geometry.Walk
variable {A : Type u} [DecidableEq A] {names : List A} {s : ℕ}

variable [Zero A] [InvolutiveNeg A] {P : Geometry.Atlas A}

def chain (ρ : Finset (Term A) → ℕ) (names : List A) (x : List A) :=
  let vs := augment (fun S => ρ (S.image Term.atom)) names x.toFinset x.length
  vs.zip x

def zeroTest (ρ : Finset (Term A) → ℕ) (names : List A) (x : Multiset A) :=
  let l := chain ρ names (arrange names x)
  decide (l = [] ∨ ρ (cycle l) < l.length)

def equal (s : ℕ) (ρ : Finset (Term A) → ℕ) (names : List A)
    (x y : Multiset A) : Bool :=
  if x.card ≤ s ∧ y.card ≤ s then zeroTest ρ names (x + opp y) else false

theorem lifted (all : ∀ a, a ∈ names) (room : P.Room s)
    (x : List A) (fit : x.length ≤ 100*s) :
    let l := chain P.R.r names x
    Good P l ∧ letters l = x ∧ l.length = x.length := by
  obtain ⟨D,hD⟩ := room
  have sub : D ⊆ names.toFinset := fun a _ => List.mem_toFinset.mpr (all a)
  let v := augment P.points.r names x.toFinset x.length
  have h : v.length = x.length ∧ P.points.Adds x.toFinset v ∧ v.toFinset ⊆ names.toFinset :=
    fresh P.points sub (by have := x.toFinset_card_le; omega)
  have e : letters (v.zip x) = x := List.map_snd_zip h.1.ge
  have f : verts (v.zip x) = v := List.map_fst_zip h.1.le
  refine ⟨?_,e,?_⟩
  · change P.points.Adds (letters (v.zip x)).toFinset (verts (v.zip x))
    rw [e,f]; exact h.2.1
  · exact (len_letters (v.zip x)).symm.trans (congrArg List.length e)

theorem zero_eq (all : ∀ a, a ∈ names) (room : P.Room s)
    {x : Multiset A} (fit : x.card ≤ 100*s) :
    zeroTest P.R.r names x = true ↔ P.Z x := by
  let l := chain P.R.r names (arrange names x)
  have h := lifted all room (arrange names x) ((arranged_length all x).trans_le fit)
  have hw : Walk.word l = x := by
    unfold Walk.word
    rw [show letters l = _ from h.2.1,arranged all]
  have b : l.length ≤ 100*s :=
    h.2.2.trans_le ((arranged_length all x).trans_le fit)
  have e := Atlas.test_at room b h.1
  rw [hw] at e
  rw [zeroTest,decide_eq_true_eq]
  exact e.symm

theorem reliable (all : ∀ a, a ∈ names) (room : P.Room s) (hs : 2 ≤ s) :
    Reliable (Atlas.rules room hs) (equal s P.R.r names) := by
  intro x y hx hy
  rw [equal,if_pos ⟨hx,hy⟩]
  exact zero_eq all room (by rw [Multiset.card_add,opp_len]; omega)

end QIso.WindowRun

