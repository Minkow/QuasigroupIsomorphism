import Quasigroup.UnaryTest

/-! Exact kernel of the unilateral row restrictions. The active
product shrinks to the product of the unary intersections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

namespace System
variable (A)

theorem unary_padded (i : I) (x : K i) :
    x ∈ A.unary i ↔ ∀ j, ∃ z, read K (strip j) z ∈ A.rows j ∧ z i = x := by
  rw [A.unary_iff]
  constructor
  · intro t j
    by_cases hi : i ∈ strip j
    · obtain ⟨y,hy,ey⟩ := t j hi
      exact ⟨extend (strip j) y,by rwa [extended],(dif_pos hi).trans ey⟩
    have z : read K (strip j) (Pi.mulSingle i x) = 1 :=
      funext fun k => Pi.mulSingle_eq_of_ne (show k.val ≠ i from fun a => hi (a ▸ k.property)) x
    exact ⟨Pi.mulSingle i x,by rw [z]; exact Subgroup.one_mem _,Pi.mulSingle_eq_same i x⟩
  intro t j hi
  obtain ⟨z,h,e⟩ := t j
  exact ⟨_,h,e⟩

theorem unary_product (x : ∀ i, K i) :
    (∃ y, product A.emb y = x) ↔ ∀ i, x i ∈ A.unary i :=
  ⟨fun ⟨y,e⟩ i => e ▸ (y i).property,fun h => ⟨fun i => ⟨x i,h i⟩,rfl⟩⟩

end System

namespace Local
variable (m : Local D B A)
include m

theorem unary_fiber (g : H) (h : g ∈ D.unaryTest B) (x : ∀ i, K i) :
    g*D.shift x ∈ D.unaryTest B ↔ ∃ y, product A.emb y = x := by
  rw [D.unary_iff] at h
  rw [A.unary_product]
  constructor
  · intro valid i
    rw [A.unary_padded]
    intro j
    obtain ⟨y,hy,ey⟩ := h i j
    obtain ⟨_,hv,w,rfl,ew⟩ := valid i j
    refine ⟨y⁻¹*(x*w),(m _ _ hy _).mp ?_,?_⟩
    · rwa [mul_assoc,← map_mul,mul_inv_cancel_left,map_mul,← mul_assoc]
    rw [Pi.mul_apply,Pi.mul_apply,Pi.inv_apply,ey,ew,inv_one,one_mul,mul_one]
  intro valid i j
  obtain ⟨y,hy,ey⟩ := h i j
  obtain ⟨z,hz,ez⟩ := (A.unary_padded i _).mp (valid i) j
  have ok := (m _ _ hy _).mpr hz
  rw [mul_assoc,← map_mul] at ok
  exact ⟨_,ok,(D.same_iff i g x (y*z)).mpr (by rw [Pi.mul_apply,ey,one_mul,ez])⟩

theorem shrink (moves : D.Respects) (ok : (D.unaryTest B).Nonempty) :
    ∃ s : Restriction D B A.emb, D.unaryTest B = coset s.r s.W ∧
      Local s.smaller s.child A.cut ∧ s.smaller.Respects := by
  obtain ⟨s,e⟩ := Restriction.retain (D.unary_closed B moves) (D.unary_contains B)
    (fun _ => Subtype.val_injective) m.unary_fiber ok
  exact ⟨s,e,s.local_rows m,s.moves moves⟩

end Local
end QIso.Glue.Active
