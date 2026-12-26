import Supplement.Index.Rectangle

/-!
# Degree bounds from a moving rectangle

For fields with at least three elements a single row suffices.
Over the binary field the first nonzero entry forces the target
of the character to have order two as well.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]
universe i j k l
variable {K : Type k} {I : Type i} {W : Type j} {Y : Type l} [Field K]
variable (R : Bool → I → K → G)
namespace Root

variable {R}

theorem binary_target (d : Nat.card K = 2) (c : PrimeLine Z)
    {f : K → Z} (h : AdditiveLabel f) {t : K} (m : f t ≠ 1) :
    t = 1 ∧ Nat.card Z = 2 := by
  have z : f 0 = 1 := by
    have e := h 0 0
    rw [add_zero] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  have e := (Binary.two d (zero_ne_one : (0:K) ≠ 1) t).resolve_left (fun q => m (q.symm ▸ z))
  subst t
  have u := (Binary.two d (zero_ne_one : (0:K) ≠ 1) (1+1)).resolve_right
    (fun k => one_ne_zero (add_left_cancel (k.trans (add_zero _).symm)))
  have y : zpowers (f 1) = ⊤ := (zpowers _).eq_top_iff'.mpr (c _ m)
  have p : f 1 ^ 2 = 1 := by rw [sq,←h,u,z]
  refine ⟨rfl,?_⟩
  have o := (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one p)
  have a := o.resolve_left (mt orderOf_eq_one_iff.mp m)
  rwa [←Nat.card_zpowers,y,card_top] at a

attribute [local instance] finiteHom

theorem rectangle [Finite G] [Finite X] [Finite I] (q : 5 ≤ Nat.card I)
    (l : Laws R) (z : Central R) (p : ColumnMoves R) (r : RowMoves R) (m : Moves R X) :
    Nat.card K ^ (Nat.card I - 1) ≤ Nat.card X ∧
    (Nat.card K = 2 → 3 * (2 ^ Nat.card I - 1) ≤ Nat.card X) := by
  obtain ⟨Z,_,_,c,b,s⟩ := supported R z m
  have h := space_bound R X c
  refine ⟨((p.single b).bound (additive R l b) s).trans h,?_⟩
  intro d
  obtain ⟨w,i,t,n⟩ := s
  obtain ⟨rfl,e⟩ := binary_target d c (additive R l b w i) n
  have o : Binary.Adds (row R (!b) (X := X) (Z := Z)) (row R b) := by
    simpa only [Bool.not_not] using r.binary (X := X) (Z := Z) (!b)
  exact (Binary.bound (p.binary b) e q (r.binary b) o w (i := i) n).trans h

end Root
end QIso.Supplement.Index
