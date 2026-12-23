import Quasigroup.AdicSource
import Quasigroup.ShiftWords

/-! Put the actual quotient D/B into the ambient permutation
module. Its induced cuts have preimages (D intersect depth) plus B. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts.Action
open Tensor Gluing
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
    {I : Type w} {R : Type r} [AddCommGroup R] {p e d : ℕ}

variable (P : Action G I A R)

open Adic
variable (z : I → R) (lands : ∀ g, P.error z g ∈ compatible P.L)

theorem invariant : letI := Adic.perm P.perm R; InvariantUnder G (compatible P.L) := by
  letI := Adic.perm P.perm R
  exact fun g _ h => P.linear_compatible g h

def ambient :
    letI := Adic.perm P.perm R
    letI := P.linearAction
    letI := (P.descent z lands).act
    Section G (I → R) P.quotient := by
  letI := Adic.perm P.perm R
  letI := P.linearAction
  letI := (P.descent z lands).act
  refine {
    rel := fun x y => ∃ h : x ∈ compatible P.L, QuotientAddGroup.mk' P.translations ⟨x,h⟩ = y
    zero := ⟨(compatible P.L).zero_mem,map_zero _⟩
    sub := ?_
    equiv := ?_
    unique := ?_
    onto := ?_ }
  · rintro x _ y _ ⟨h,rfl⟩ ⟨k,rfl⟩
    exact ⟨(compatible P.L).sub_mem h k,map_sub (QuotientAddGroup.mk' P.translations) ⟨x,h⟩ ⟨y,k⟩⟩
  · rintro g x _ ⟨h,rfl⟩
    exact ⟨P.invariant g x h,((P.descent z lands).project g ⟨_,h⟩).symm⟩
  · rintro x _ _ ⟨h,rfl⟩ ⟨k,rfl⟩
    rfl
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective P.translations y
  exact ⟨x.val,x.property,rfl⟩

theorem ambient_domain :
    letI := Adic.perm P.perm R
    letI := P.linearAction
    letI := (P.descent z lands).act
    (P.ambient z lands).domain = compatible P.L := by
  letI := Adic.perm P.perm R
  letI := P.linearAction
  letI := (P.descent z lands).act
  ext x
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem ambient_kernel :
    letI := Adic.perm P.perm R
    letI := P.linearAction
    letI := (P.descent z lands).act
    (P.ambient z lands).kernel = (imageRows P.L).range := by
  letI := Adic.perm P.perm R
  letI := P.linearAction
  letI := (P.descent z lands).act
  ext x
  constructor
  · rintro ⟨h,t⟩
    exact (QuotientAddGroup.eq_zero_iff (N := P.translations) ⟨x,h⟩).mp t
  intro h
  exact ⟨rows_le P.L h,(QuotientAddGroup.eq_zero_iff (N := P.translations) _).mpr h⟩

end QIso.Shifts.Action
