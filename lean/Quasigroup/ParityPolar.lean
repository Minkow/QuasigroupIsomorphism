import Quasigroup.ParityAlternating

/-! Maximal singular spaces and their annihilators for a nonsingular polar form. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parity
open Module Submodule
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {D E T : Submodule K V} {B : V →ₗ[K] Dual K V} {x y : V}

variable {X Y Z : Submodule K V} {n : ℕ} {Q : V → K}

structure Polar (n : ℕ) (Q : V → K) (B : V →ₗ[K] Dual K V) : Prop where
  size : finrank K V = n+n
  inj : Function.Injective B
  pol (x y : V) : Q (x+y) = Q x + Q y + B x y

structure Wall (n : ℕ) (Q : V → K) (X : Submodule K V) : Prop where
  zero : ∀ x ∈ X, Q x = 0
  rank : finrank K X = n

variable (s : Polar n Q B)
include s

theorem orth (a : Wall n Q X) (m : x ∈ X) (l : y ∈ X) : B x y = 0 := by
  have e := s.pol x y
  rw [a.zero _ (X.add_mem m l),a.zero _ m,a.zero _ l,zero_add,zero_add] at e
  exact e.symm

theorem image_size (X : Submodule K V) : finrank K ↥(X.map B) = finrank K X :=
  (equivMapOfInjective B s.inj X).finrank_eq.symm

variable [FiniteDimensional K V]

theorem self_dual (a : Wall n Q X) : X.dualAnnihilator = X.map B := by
  apply (eq_of_le_of_finrank_le ?_ ?_).symm
  · rintro _ ⟨x,m,rfl⟩
    exact (mem_dualAnnihilator _).mpr fun _ l => orth s a m l
  rw [image_size s,a.rank]
  have t := Subspace.finrank_add_finrank_dualAnnihilator_eq X
  rw [a.rank,s.size] at t
  omega

theorem domain_dual (a : Wall n Q X) (b : Wall n Q Y) (c : Wall n Q Z) :
    (X ⊓ (Y ⊔ Z)).dualAnnihilator = (X ⊔ (Y ⊓ Z)).map B := by
  rw [Subspace.dualAnnihilator_inf_eq,dualAnnihilator_sup_eq,self_dual s a,
    self_dual s b,self_dual s c,Submodule.map_sup,Submodule.map_inf B s.inj]

theorem domain_size (a : Wall n Q X) (b : Wall n Q Y) (c : Wall n Q Z) :
    finrank K ↥(X ⊓ (Y ⊔ Z)) + finrank K ↥(Y ⊓ Z) =
      n + finrank K ↥(X ⊓ (Y ⊓ Z)) := by
  have t := Subspace.finrank_add_finrank_dualAnnihilator_eq (X ⊓ (Y ⊔ Z))
  rw [domain_dual s a b c,image_size s,s.size] at t
  have h := finrank_sup_add_finrank_inf_eq X (Y ⊓ Z)
  rw [a.rank] at h
  omega

end QIso.Parity
