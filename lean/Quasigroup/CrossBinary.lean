import Quasigroup.CrossAction
import Mathlib.Algebra.BigOperators.Pi

/-! Detect binary patterns in an abelian group without adjoining
roots. Iterated differences select a single summand of a subset sum. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {I : Type w} {L : End M} {D : I → End M} {x : (I → Bool) → M}

structure Binary (L : End M) (D : I → End M) (x : (I → Bool) → M) : Prop where
  comm : ∀ i, Commute (D i) L
  bit : ∀ i c, D i (x c) = if c i then L (x c) else 0
  survives : ∀ c n, (L^n) (x c) ≠ 0

def chooseBit (L : End M) (D : I → End M) (t : I → Bool) (i : I) : End M :=
  if t i then D i else L-D i

def detector (L : End M) (D : I → End M) (t : I → Bool) : List I → End M
  | [] => 1
  | i::s => chooseBit L D t i * detector L D t s

namespace Binary
variable (b : Binary L D x)
include b

theorem read (t c : I → Bool) (i : I) (n : ℕ) :
    chooseBit L D t i ((L^n) (x c)) =
      if t i = c i then (L^(n+1)) (x c) else 0 := by
  have m : D i ((L^n) (x c)) = (L^n) (D i (x c)) :=
    congrArg (fun r : End M => r (x c)) ((b.comm i).pow_right n).eq
  have f : L ((L^n) (x c)) = (L^n) (L (x c)) :=
    congrArg (fun r : End M => r (x c)) ((Commute.refl L).pow_right n).eq
  rw [chooseBit,pow_succ]
  have d : (L-D i) ((L^n) (x c)) = L ((L^n) (x c)) - D i ((L^n) (x c)) := rfl
  rw [AddMonoid.End.coe_mul,Function.comp_apply]
  cases t i <;> cases e : c i <;>
    simp only [e,Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,d,m,b.bit,
      map_zero,sub_zero,f,sub_self]

theorem evaluate (t c : I → Bool) (s : List I) :
    detector L D t s (x c) =
      if ∀ i ∈ s, t i = c i then (L^s.length) (x c) else 0 := by
  induction s with
  | nil => simp [detector]
  | cons i s ih =>
    rw [detector,AddMonoid.End.coe_mul,Function.comp_apply,ih,List.length_cons]
    by_cases a : ∀ j ∈ s, t j = c j
    · rw [if_pos a,b.read]
      by_cases d : t i = c i
      · rw [if_pos d,if_pos (show ∀ k ∈ i::s, t k = c k from List.forall_mem_cons.mpr ⟨d,a⟩)]
      rw [if_neg d,if_neg (fun v : ∀ k ∈ i::s, t k = c k => d (v i List.mem_cons_self))]
    rw [if_neg a,map_zero]
    simp only [List.forall_mem_cons,a,and_false,if_false]

variable [Fintype I]

theorem select (t c : I → Bool) :
    detector L D t Finset.univ.toList (x c) =
      if t = c then (L^Fintype.card I) (x c) else 0 := by
  rw [b.evaluate]
  simp [funext_iff]

def sum (x : (I → Bool) → M) (q : (I → Bool) → Bool) :=
  ∑ c, if q c then x c else 0

theorem isolate (t : I → Bool) (q : (I → Bool) → Bool) :
    detector L D t Finset.univ.toList (sum x q) =
      if q t then (L^Fintype.card I) (x t) else 0 := by
  rw [sum,map_sum,Finset.sum_eq_single t]
  · cases q t <;> simp [b.select]
  · intro c _ ne
    simp only [apply_ite _,map_zero,b.select,if_neg ne.symm,ite_self]
  simp

theorem inject : Function.Injective (sum x) := by
  intro f g e
  funext t
  have k := congrArg (fun a => detector L D t Finset.univ.toList a) e
  dsimp only at k
  rw [b.isolate,b.isolate] at k
  have h := b.survives t (Fintype.card I)
  cases a : f t <;> cases d : g t <;> simp only [a,d,Bool.false_eq_true,if_false,if_true] at k ⊢
  · exact (h k.symm).elim
  exact (h k).elim

theorem count [Finite M] : 2^(2^Fintype.card I) ≤ Nat.card M := by
  have h := Nat.card_le_card_of_injective _ b.inject
  rw [Nat.card_fun,Nat.card_fun,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    Nat.card_eq_fintype_card] at h
  exact h

end Binary

end QIso.Cross
