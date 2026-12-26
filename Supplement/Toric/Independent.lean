import Supplement.Toric.Blocks

/-!
# Independent coordinates in the cubic ring

Suppose that the moving part of each block meets both the moving and
the fixed part of some other block. Use one bit per edge and retain
two additional bits at each vertex by multiplying by the other projector.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Toric
open Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G] {I : Type w} [Fintype I]

omit [Fintype I] in
theorem edge_mem (R : G →* Ops V) (a : I → G) (i j : I) : R (a i*a j) ∈ ringOf R a := by
  rw [map_mul]
  exact (ringOf R a).mul_mem (member R a i) (member R a j)

namespace Cubes
variable {R : G →* Ops V} {a x : I → G} {i j k : I}
variable [CharP (Ops V) 2] (c : Cubes R a x)
include c
attribute [local instance] finiteOps

theorem independent [Finite V] [Nontrivial I]
    (h : ∀ j, ∃ i, i ≠ j ∧ proj R a i * proj R a j ≠ proj R a j) :
    2 ^ ((Fintype.card I).choose 2 + 2 * Fintype.card I) ≤ Nat.card V := by
  choose u d v using h
  let A := (ringOf R a).toAddSubgroup
  let f (i j : I) := bit (R (a i * a j))
  let g (i : I) := two (R (a i)) (proj R a (u i) * R (a i))
  have mem (i j : I) (b : Bool) : f i j b ∈ A := bit_mem (A := A) (edge_mem R a i j) b
  have one (i : I) (z : Bool × Bool) : g i z ∈ A :=
    two_mem (A := A) (member R a i) ((ringOf R a).mul_mem (c.mem_proj _) (member R a i)) z
  have t : Nat.card Bool ^ (Fintype.card I).choose 2 *
      Nat.card (Bool × Bool) ^ Fintype.card I ≤ Nat.card A := by
    apply labels A f g mem one
    · intro i
      refine ⟨cut R (x i),?_,?_⟩
      · apply two_inj
        · rw [c.value]
          exact c.single_ne _
        · rw [cut_left (c.fixed i _),c.value]
          exact c.pair_ne (d i)
        rw [cut_left (c.fixed i _),c.value]
        exact (v i).symm
      intro j ji z
      have e := cut_fixed R (c.other i j ji.symm)
      apply two_zero e
      rw [cut_left (c.fixed i _),e,mul_zero]
    intro i j ij
    refine ⟨pairCut R (x i) (x j),?_,?_,?_⟩
    · intro b b' z
      simp only [f,map_bit,c.pair ij] at z
      exact bit_inj (c.pair_ne ij) z
    · intro s t b off
      unfold f
      rw [map_bit,c.edge_off ij s t off,zero_bit]
    intro k z
    apply two_zero (c.single_off k)
    rw [pairCut,AddMonoidHom.comp_apply,cut_left (c.fixed j _),cut_left (c.fixed i _),
      ←AddMonoidHom.comp_apply,←pairCut,c.single_off,mul_zero]
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,←sq,←pow_mul,
    ←pow_add] at t
  exact t.trans c.size

end Cubes
end QIso.Supplement.Toric
