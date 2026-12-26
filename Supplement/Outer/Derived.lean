import Quasigroup.OuterAction

/-!
# Derived subgroups and outer automorphisms

Each step records one family of representatives of the automorphisms
in a derived subgroup. Representatives need not be chosen coherently.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Outer
open Subgroup Factors
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H] {n : ℕ}

structure Closed (P : G → Prop) : Prop where
  one : P 1
  mul : ∀ {x y}, P x → P y → P (x*y)

theorem Closed.inv [Finite G] {P : G → Prop} (c : Closed P) {x : G} (a : P x) : P x⁻¹ := by
  have powers (l : ℕ) : P (x^l) := by
    induction l with
    | zero => rw [pow_zero]; exact c.one
    | succ l ih => rw [pow_succ]; exact c.mul ih a
  have t := powers (orderOf x - 1)
  rwa [pow_sub x (orderOf_pos x),pow_orderOf_eq_one,one_mul,pow_one] at t

theorem step [Finite G] {P Q : G → Prop} (c : Closed Q)
    (prev : ∀ x ∈ derivedSeries G n, P x)
    (comm : ∀ a b, P a → P b → Q ⁅a,b⁆) : ∀ x ∈ derivedSeries G (n+1), Q x := by
  let S : Subgroup G := {
    carrier := {x | Q x}
    one_mem' := c.one
    mul_mem' := c.mul
    inv_mem' := c.inv }
  have l : derivedSeries G (n+1) ≤ S := by
    rw [derivedSeries_succ]
    exact commutator_le.mpr (fun a ha b hb => comm a b (prev a ha) (prev b hb))
  exact fun _ m => l m

theorem ratio (a b : G) : ⁅a,b⁆ = (a*b)*(b*a)⁻¹ := by
  rw [commutatorElement_def,mul_inv_rev,mul_assoc (a*b)]

theorem derived_outer (l : derivedSeries (MulAut G) n ≤ inners G) :
    derivedSeries (Out G) n = ⊥ := by
  rw [←map_derivedSeries_eq (QuotientGroup.mk'_surjective (inners G)),Subgroup.map_eq_bot_iff,
    QuotientGroup.ker_mk']
  exact l

theorem inner_congr (e : G ≃* H) (g : G) :
    MulAut.congr e (MulAut.conj g) = MulAut.conj (e g) := by
  apply MulEquiv.ext
  intro h
  obtain ⟨x,rfl⟩ := e.surjective h
  change e (MulAut.conj g (e.symm (e x))) = _
  rw [e.symm_apply_apply,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]

def equivalence (e : G ≃* H) : Out G ≃* Out H := by
  apply QuotientGroup.congr _ _ (MulAut.congr e)
  apply le_antisymm
  · rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨e g,(inner_congr e g).symm⟩
  rintro _ ⟨h,rfl⟩
  obtain ⟨g,rfl⟩ := e.surjective h
  exact ⟨_,⟨g,rfl⟩,inner_congr e g⟩

theorem transport (e : G ≃* H) (s : IsSolvable (Out G)) : IsSolvable (Out H) :=
  solvable_of_surjective (f := (equivalence e).toMonoidHom) (equivalence e).surjective

end QIso.Supplement.Outer
