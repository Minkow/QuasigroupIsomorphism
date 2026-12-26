import Supplement.Primitive.Local

/-!
# Counting the kernel and the permutation of the factors

Use a largest local image. This avoids replacing it by the entire
automorphism group, which need not preserve a stabilizer class.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal]
variable {q : M →* T} {x : X}
namespace Rows
variable (D : Rows q x)
open Finset

theorem order [Finite G] [Finite T] [IsSimpleGroup T]
    (faith : Function.Injective (conjugate M)) :
    ∃ i : Fin D.r, Nat.card G ≤ D.r.factorial * Nat.card (D.act i).range ^ D.r := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => Nat.card (D.act i).range)
    ⟨⟨0,D.pos⟩,mem_univ _⟩
  let t (g : D.shuffle.ker) (j : Fin D.r) : (D.act j).range := (D.act j).rangeRestrict g
  have inj : Function.Injective t := fun _ _ e =>
    D.detects faith (funext fun j => congrArg Subtype.val (congrFun e j))
  have h := Nat.card_le_card_of_injective t inj
  rw [Nat.card_pi] at h
  have v := h.trans (prod_le_prod' (fun j m => hi j m))
  rw [prod_const,card_univ,Fintype.card_fin] at v
  have c := D.shuffle.range.card_le_card_group
  rw [Nat.card_perm,Nat.card_fin] at c
  refine ⟨i,?_⟩
  rw [←D.shuffle.ker.index_mul_card,index_ker]
  exact Nat.mul_le_mul c v

end Rows

end QIso.Supplement.Primitive
