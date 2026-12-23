import Quasigroup.SocleProduct
import Quasigroup.Forcing

/-! The prime test for the next characteristic layer. A soluble
minimal normal subgroup is abelian, and the p-torsion subgroup for
any prime dividing its order must exhaust it. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Socle
open Subgroup Factors
universe u v w x
variable {G : Type u} [Group G] {V : Type v} [Group V] {p : ℕ}
  {A : Subgroup G}

theorem Atom.abelian (h : Atom A) [IsSolvable A] :
    ∀ x ∈ A, ∀ y ∈ A, Commute x y := by
  letI := h.normal
  letI := (A.nontrivial_iff_ne_bot).mpr h.nonzero
  have zero : ⁅A,A⁆ = ⊥ := by
    by_contra ne
    have down : ⁅A,A⁆ ≤ A := (commutator_le_inf _ _).trans inf_le_left
    have e := le_antisymm down (h.minimal _ (commutator_normal _ _) down ne)
    apply (IsSolvable.commutator_lt_top_of_nontrivial A).ne
    apply Subgroup.map_injective (f := A.subtype) Subtype.val_injective
    change (⁅(⊤ : Subgroup A),⊤⁆ : Subgroup A).map A.subtype = _
    rw [map_commutator,← MonoidHom.range_eq_map,range_subtype,e]
  intro x hx y hy
  have e := commutator_mem_commutator hx hy
  rw [zero,mem_bot] at e
  exact commutatorElement_eq_one_iff_mul_comm.mp e

theorem Atom.torsion (h : Atom A) (comm : ∀ x ∈ A, ∀ y ∈ A, Commute x y)
    {z : G} (mem : z ∈ A) (ne : z ≠ 1) (ord : z^p = 1) : Elementary p A := by
  let T : Subgroup G := {
    carrier := {x | x ∈ A ∧ x^p = 1}
    one_mem' := ⟨A.one_mem,one_pow _⟩
    mul_mem' := fun {x y} a b => ⟨A.mul_mem a.1 b.1,by
      rw [(comm x a.1 y b.1).mul_pow,a.2,b.2,one_mul]⟩
    inv_mem' := fun a => ⟨A.inv_mem a.1,by rw [inv_pow,a.2,inv_one]⟩ }
  have norm : T.Normal := ⟨fun x hx g => ⟨h.normal.conj_mem _ hx.1 _,by
    rw [conj_pow,hx.2,mul_one,mul_inv_cancel]⟩⟩
  have nz : T ≠ ⊥ := by
    intro e
    have t : z ∈ T := ⟨mem,ord⟩
    rw [e,mem_bot] at t
    exact ne t
  have le := h.minimal T norm (fun _ a => a.1) nz
  exact fun _ => ⟨comm,fun _ hx => (le hx).2⟩

theorem Atom.prime [Finite G] (h : Atom A) [IsSolvable A] :
    ∃ p, Nat.Prime p ∧ Elementary p A := by
  letI := (A.nontrivial_iff_ne_bot).mpr h.nonzero
  obtain ⟨p,prime,dvd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (Finite.one_lt_card (α := A)))
  letI : Fact (Nat.Prime p) := ⟨prime⟩
  obtain ⟨z,e⟩ := exists_prime_orderOf_dvd_card' (G := A) p dvd
  have ne : z ≠ 1 := by
    rintro rfl
    exact prime.ne_one (by rw [← e,orderOf_one])
  have power : z^p = 1 := by rw [← e,pow_orderOf_eq_one]
  exact ⟨p,prime,h.torsion h.abelian z.property (fun a => ne (Subtype.ext a))
    (congrArg (fun y : A => y.val) power)⟩

theorem no_prime [Finite G] (none : ∀ p, Nat.Prime p → selected p G = ⊥) :
    Reduced G := by
  intro H norm s
  by_contra nz
  obtain ⟨B,le,h⟩ := atom_inside norm nz
  letI : IsSolvable B := solvable_of_solvable_injective (f := inclusion le)
    (fun _ _ e => Subtype.ext (congrArg (fun x : H => x.val) e))
  obtain ⟨p,pri,elem⟩ := h.prime
  exact h.nonzero (bot_unique ((atom_le h elem).trans (le_of_eq (none p pri))))

theorem selected_iso (p : ℕ) (e : G ≃* V) : (selected p G).map e.toMonoidHom = selected p V := by
  refine le_antisymm (selected_image p _ e.surjective) ?_
  intro x hx
  have h := selected_image p e.symm.toMonoidHom e.symm.surjective (Subgroup.mem_map_of_mem _ hx)
  exact ⟨_,h,e.apply_symm_apply x⟩

theorem selected_ne (p : ℕ) (e : G ≃* V) : selected p G ≠ ⊥ ↔ selected p V ≠ ⊥ := by
  rw [← selected_iso p e]
  exact not_congr (Subgroup.map_injective (f := e.toMonoidHom) e.injective).eq_iff.symm
    |>.trans (by rw [Subgroup.map_bot])

end QIso.Socle
