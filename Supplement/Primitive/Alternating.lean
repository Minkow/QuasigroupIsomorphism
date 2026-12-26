import Supplement.Primitive.Letters
import Supplement.Primitive.Order
import Supplement.Primitive.Budget

/-!
# Alternating socles in the primitive alternative

The product clause is constructed with the actual permutation of
the kernels. In degree six we use the order clause instead.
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
variable [IsSimpleGroup T]

theorem alternate_product (faith : Function.Injective (conjugate M))
    {l : ℕ} (e : T ≃* Alt l) (h : 5 ≤ l) (ne : l ≠ 6) (degree : 2^D.r ≤ n) :
    Nonempty (ProductAction G n) := by
  obtain ⟨p,inj⟩ := letter_map (I := Fin l) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin])
  let f := p.comp (MulAut.congr e).toMonoidHom
  have k : Function.Injective f := inj.comp (MulAut.congr e).injective
  let base : D.shuffle.ker →* (Fin D.r → Perm (Fin l)) := {
    toFun a i := f (D.act i a)
    map_one' := funext fun i => by rw [map_one,map_one]; rfl
    map_mul' a b := funext fun i => by rw [map_mul,map_mul]; rfl
  }
  let relabel : (Fin D.r → Alt l) ≃* (Fin D.r → T) :=
    MulEquiv.piCongrRight (fun _ => e.symm)
  let j := relabel.trans D.split.symm
  let power := M.subtype.comp j.toMonoidHom
  have a : power.range = M := by
    apply le_antisymm
    · rintro _ ⟨z,rfl⟩
      exact (j z).property
    intro x m
    obtain ⟨z,t⟩ := j.surjective ⟨x,m⟩
    exact ⟨z,congrArg Subtype.val t⟩
  refine ⟨⟨l,D.r,D.pos,degree,D.shuffle,base,?_,power,M.subtype_injective.comp j.injective,
    by rw [a]; infer_instance⟩⟩
  exact fun b c t => D.detects faith (funext fun i => k (congrFun t i))

variable [Finite T]

theorem six_index (e : T ≃* Alt 6) {U : Subgroup T} (ne : U ≠ ⊤) : 6 ≤ U.index := by
  have h := (simple_perm_bound T).trans (Nat.factorial_le (leastIndex_le ne))
  rw [Nat.card_congr e.toEquiv] at h
  by_contra! low
  have u := h.trans (Nat.factorial_le (by omega : U.index ≤ 5))
  have t := alt_order (by decide : 5 ≤ 6)
  norm_num [Nat.factorial] at u t
  omega

omit [IsSimpleGroup T] in
theorem six_cost (e : T ≃* Alt 6) (J : Subgroup (MulAut T)) : bits J ≤ 11 := by
  have t := J.card_le_card_group
  rw [Nat.card_congr (MulAut.congr e).toEquiv] at t
  have u := t.trans (aut_alt (I := Fin 6) (by simp))
  rw [Fintype.card_fin] at u
  have v : Nat.card J ≤ 2^11 := u.trans (by decide)
  have m := monotone Nat.card_pos v
  rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one,Nat.cast_ofNat] at m
  exact m

include D in
theorem alternating [Finite G] [IsPretransitive M X] (faith : Function.Injective (conjugate M))
    (large : 25 ≤ Nat.card X) (proper : viewed q x ≠ ⊤)
    {l : ℕ} (h : Factors.Alternating T l) :
    Nonempty (ProductAction G (Nat.card X)) ∨ bits G ≤ budget (Nat.card X) := by
  obtain ⟨l5,⟨e⟩⟩ := h
  have v := D.bound.trans D.degree_eq.le
  by_cases p : l = 6
  · subst l
    obtain ⟨i,t⟩ := D.order faith
    have z := mul_le_mul_of_nonneg_left (six_cost e (D.act i).range) (Nat.cast_nonneg (α := ℝ) D.r)
    exact Or.inr ((count t).trans ((add_le_add_left z _).trans
      (pay_six large ((Nat.pow_le_pow_left (six_index e proper) D.r).trans v))))
  have k := index_five D.na _ proper
  exact Or.inl (D.alternate_product faith e l5 p
    ((Nat.pow_le_pow_left (by omega : 2 ≤ (viewed q x).index) _).trans v))

end Rows

end QIso.Supplement.Primitive
