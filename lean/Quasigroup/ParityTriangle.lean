import Quasigroup.ParityRadical

/-! In the family label, the dimension term may be added instead of
subtracted. This avoids truncated natural subtraction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parity
open Module Submodule
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
  {D E T : Submodule K V} {B : V →ₗ[K] Dual K V} {x y : V}

variable {X Y Z : Submodule K V} {n : ℕ} {Q : V → K}

def label (n : ℕ) (X Y : Submodule K V) : ZMod 2 :=
  ((n + finrank K ↥(X ⊓ Y) : ℕ) : ZMod 2)

theorem base (a : Wall n Q X) : label n X X = 0 := by
  unfold label
  rw [inf_idem,a.rank,← Nat.cast_zero (R := ZMod 2),ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  omega

theorem opposite_label (h : finrank K ↥(X ⊓ Y) + 1 = n) : label n X Y ≠ 0 := by
  unfold label
  rw [← Nat.cast_zero (R := ZMod 2),Ne,ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  omega

theorem triangle [FiniteDimensional K V] (s : Polar n Q B)
    (a : Wall n Q X) (b : Wall n Q Y) (c : Wall n Q Z) :
    label n X Z = label n X Y + label n Y Z := by
  obtain ⟨f,pick⟩ := split (inf_le_right : X ⊓ (Y ⊔ Z) ≤ Y ⊔ Z)
  let T := (X ⊓ (Y ⊔ Z)).dualRestrict.comp (B.comp f)
  have alt : ∀ u, T u u = 0 := alternating s a b c pick
  obtain ⟨m,e⟩ := even alt
  have hi := radical_size s a b c pick
  have lo := domain_size s a b c
  unfold T at e
  unfold label
  rw [← Nat.cast_add,ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  omega

end QIso.Parity
