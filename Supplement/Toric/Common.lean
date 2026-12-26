import Supplement.Toric.Independent

/-!
# A common moving part

If all other cubic blocks move the entire moving part of t, the
pair product on any two of those blocks is still the identity on
that part. Multiplying by the t-th block therefore yields a second
independent bit on each edge avoiding t.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Toric
open Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G] {I : Type w} [Fintype I]

namespace Cubes
variable {R : G →* Ops V} {a x : I → G} {i j k : I}
variable [CharP (Ops V) 2] (c : Cubes R a x)
include c
attribute [local instance] finiteOps
variable [Nontrivial I] {t : I}

omit [Fintype I] [CharP (Ops V) 2] in
theorem different (h : ∀ i, i ≠ t → proj R a i * proj R a t = proj R a t)
    (it : i ≠ t) (jt : j ≠ t) :
    proj R a i * proj R a j ≠ proj R a i * proj R a j * R (a t) := by
  let s := proj R a i * proj R a j
  have z : s * proj R a t = proj R a t := by unfold s; rw [mul_assoc,h j jt,h i it]
  intro b
  change s = s * R (a t) at b
  have u : s * R (a t)⁻¹ = s := by
    calc
      _ = (s * R (a t)) * R (a t)⁻¹ := congrArg (· * R (a t)⁻¹) b
      _ = s := by rw [mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]
  apply c.single_ne t
  calc
    _ = s * proj R a t := z.symm
    _ = 0 := by rw [proj,mul_sub,u,←b,sub_self]

theorem common [Finite V] (t : I)
    (h : ∀ i, i ≠ t → proj R a i * proj R a t = proj R a t) :
    2 ^ (2 * (Fintype.card I - 1).choose 2) ≤ Nat.card V := by
  let J := Finset.univ.erase t
  let A := (ringOf R a).toAddSubgroup
  let f (i j : J) := two (R (a i * a j)) (R (a i * a j) * R (a t))
  have mem (i j : J) (z : Bool × Bool) : f i j z ∈ A :=
    two_mem (A := A) (edge_mem R a _ _) ((ringOf R a).mul_mem
      (edge_mem R a _ _) (member R a _)) z
  have w : Nat.card (Bool × Bool) ^ (Fintype.card J).choose 2 ≤ Nat.card A := by
    apply pairs A f mem
    intro i j d
    have ij : (i:I) ≠ j := fun q => d (Subtype.ext q)
    have n (s : J) : (s:I) ≠ t := (Finset.mem_erase.mp s.property).1
    let P := pairCut R (x i) (x j)
    have r (b : Ops V) : P (b * R (a t)) = P b * R (a t) := by
      simp only [P,pairCut,AddMonoidHom.comp_apply,cut_right (cut_fixed R (c.other _ t (n i))),
        cut_right (cut_fixed R (c.other _ t (n j)))]
    have y : P (R (a i * a j)) = proj R a i * proj R a j := c.pair ij
    refine ⟨P,?_,?_⟩
    · apply two_inj
      · rw [y]
        exact c.pair_ne ij
      · rw [r,y]
        intro e
        apply c.pair_ne ij
        have z := congrArg (· * R (a t)⁻¹) e
        dsimp only at z
        rwa [mul_assoc _ (R (a t)),←map_mul,mul_inv_cancel,map_one,mul_one,zero_mul] at z
      rw [r,y]
      exact c.different h (n i) (n j)
    intro u v b off
    have zero : P (R (a u * a v)) = 0 := c.edge_off ij _ _ (by
      simp only [Ne,Subtype.val_inj]
      exact off)
    apply two_zero zero
    rw [r,zero,zero_mul]
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,←sq,←pow_mul,
    Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ t),Finset.card_univ] at w
  exact w.trans c.size

theorem alternative [Finite V] :
    2 ^ ((Fintype.card I).choose 2 + 2 * Fintype.card I) ≤ Nat.card V ∨
    2 ^ (2 * (Fintype.card I - 1).choose 2) ≤ Nat.card V := by
  by_cases h : ∀ j, ∃ i, i ≠ j ∧ proj R a i * proj R a j ≠ proj R a j
  · exact Or.inl (c.independent h)
  push_neg at h
  obtain ⟨t,e⟩ := h
  exact Or.inr (c.common t e)

end Cubes
end QIso.Supplement.Toric
