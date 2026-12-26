import Quasigroup.AutRough
import Supplement.Primitive.Degree

/-!
# Regular normal subgroups of a primitive group

A nontrivial normal subgroup is transitive. Its centralizer is
semiregular. This pays for every regular case without a hypothesis
on the structure of the normal subgroup.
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

theorem transitive (k : Function.Injective (toPermHom G X)) (p : IsPreprimitive G X)
    (nz : M ≠ ⊥) : IsPretransitive M X := by
  apply IsQuasiPreprimitive.isPretransitive_of_normal (G := G)
  intro h
  refine nz (bot_unique (fun a ha => Subgroup.mem_bot.mpr (k ?_)))
  rw [map_one]
  apply Perm.ext
  intro x
  exact mem_fixedPoints.mp (h.symm ▸ Set.mem_univ x : x ∈ fixedPoints M X) ⟨a,ha⟩

omit [M.Normal] in
theorem moves [IsPretransitive M X] : Overlap.Transitive (toPermHom G X) M := by
  intro x y
  obtain ⟨g,e⟩ := exists_smul_eq M x y
  exact ⟨g.val,g.property,e⟩

omit [M.Normal] in
theorem centralizer [Finite X] [Nonempty X] (k : Function.Injective (toPermHom G X))
    [IsPretransitive M X] {U : Subgroup G} (p : ∀ a ∈ U, ∀ b ∈ M, a*b = b*a) :
    Nat.card U ≤ Nat.card X := by
  let x := Classical.arbitrary X
  have e (a : U) (b : G) (v : b ∈ M) : (toPermHom G X) a.val * (toPermHom G X) b =
      (toPermHom G X) b * (toPermHom G X) a.val := by
    rw [←map_mul,←map_mul,p _ a.property _ v]
  exact Nat.card_le_card_of_injective (fun a : U => a.val • x) fun a b h =>
    Subtype.ext (k (comm_ext (moves (M := M)) (e a) (e b) x h))

theorem central_comm (a : G) (h : a ∈ (conjugate M).ker) (b : G) (t : b ∈ M) : a*b = b*a := by
  apply mul_inv_eq_iff_eq_mul.mp
  have e : conjugate M a ⟨b,t⟩ = ⟨b,t⟩ := by
    rw [MonoidHom.mem_ker.mp h,MulAut.one_apply]
  exact congrArg Subtype.val e

variable [Finite G] [Finite X] [Nontrivial X]

theorem regular (k : Function.Injective (toPermHom G X)) [IsPretransitive M X]
    (eq : Nat.card M ≤ Nat.card X) :
    bits G ≤ (1 + Real.logb 2 (Nat.card X))*Real.logb 2 (Nat.card X) := by
  have upper : Nat.card G ≤ Nat.card X ^ (1 + Nat.log 2 (Nat.card X)) := by
    rw [←(conjugate M).ker.card_mul_index,index_ker,pow_add,pow_one]
    apply Nat.mul_le_mul (centralizer k (M := M) central_comm)
    exact (aut_rough M (conjugate M).range).trans
      ((Nat.pow_le_pow_left eq _).trans
        (Nat.pow_le_pow_right Nat.card_pos (Nat.log_mono_right eq)))
  have u := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr upper)
  rw [Nat.cast_pow,Real.logb_pow,Nat.cast_add,Nat.cast_one] at u
  refine u.trans (mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) ?_)
  · simpa only [Nat.cast_ofNat] using Real.natLog_le_logb (Nat.card X) 2
  exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.card_pos (α := X))

omit [Finite G] in
theorem faithful_conjugation (k : Function.Injective (toPermHom G X)) (p : IsPreprimitive G X)
    (large : Nat.card X < Nat.card M) : Function.Injective (conjugate M) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  by_contra h
  haveI := transitive k p h
  exact large.not_ge (centralizer k (M := (conjugate M).ker)
    (fun a m b v => (central_comm b v a m).symm))

omit [Finite G] [M.Normal] in
theorem nonabelian (k : Function.Injective (toPermHom G X)) [IsPretransitive M X]
    (large : Nat.card X < Nat.card M) : Nonabelian M := by
  by_contra h
  apply large.not_ge
  apply centralizer k (M := M)
  intro a b c d
  exact congrArg Subtype.val (by_contra fun n => h ⟨⟨a,b⟩,⟨c,d⟩,n⟩)

end QIso.Supplement.Primitive
