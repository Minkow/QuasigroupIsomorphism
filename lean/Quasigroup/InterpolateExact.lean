import Quasigroup.InterpolateCandidates

/-! The exact set of affine maps. Completeness needs a list of all input names, in any order and with any multiplicities. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}

def enumerate (b : ℕ) (xs : List X) (R : X → Finset Y) :=
  (candidates b xs R).filter fun f => check b R f

theorem sound {f : X → Y} (h : f ∈ enumerate b xs R) : Aff f ∧ Enough b R f :=
  (check_iff _).mp (mem_filter.mp h).2

theorem exact_iff (full : ∀ x, x ∈ xs) (f : X → Y) :
    f ∈ enumerate b xs R ↔ Aff f ∧ Fintype.card X ≤ b*(winning R f).card := by
  refine ⟨sound,fun h => ?_⟩
  have hb : 0 < b := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le h.2)
  exact mem_filter.mpr ⟨no_loss hb full h.1 h.2,(check_iff _).mpr h⟩

theorem independent {ys : List X} (xall : ∀ x, x ∈ xs) (yall : ∀ y, y ∈ ys) :
    enumerate b xs R = enumerate b ys R := by
  ext f
  rw [exact_iff xall,exact_iff yall]

theorem intercept (full : ∀ x, x ∈ xs) (L : X →+ Y) (c : Y) :
    (fun x => L x+c) ∈ enumerate b xs R ↔
      Fintype.card X ≤ b*(univ.filter fun x => L x+c ∈ R x).card := by
  rw [exact_iff full]
  exact and_iff_right ⟨L,c,fun _ => rfl⟩

end QIso.Interpolate

