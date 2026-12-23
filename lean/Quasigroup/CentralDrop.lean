import Quasigroup.ClassLevels
import Quasigroup.PerfectResidue

/-! Replace scalar and isotypic decomposition by two centralizer
implications. The argument works with every nilpotent normal subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

def Detects (R A : Subgroup G) :=
  ∀ H : Subgroup G, ⁅H,R⁆ ≤ A → ⁅(⊤ : Subgroup G),H⁆ ≤ A

def Next (R A B : Subgroup G) :=
  ∀ H : Subgroup G, H ≤ B ↔ ⁅H,R⁆ ≤ A

theorem perfect_twice [A.Normal] (p : Perfect (⊤ : Subgroup G))
    (e : ⁅(⊤ : Subgroup G),⁅(⊤ : Subgroup G),H⁆⁆ ≤ A) :
    ⁅(⊤ : Subgroup G),H⁆ ≤ A := by
  have q : ⁅⁅(⊤ : Subgroup G),(⊤ : Subgroup G)⁆,H⁆ ≤ A := by
    apply rotate
    · rwa [commutator_comm]
    rwa [commutator_comm H,commutator_comm]
  rwa [p] at q

variable [A.Normal] (p : Perfect (⊤ : Subgroup G)) (a : Detects R A)
    (b : Detects R B) (step : Next R A B)
include p a b step

theorem drop (e : ⁅H,R⁆ ≤ B) : H ≤ B := by
  have q := a _ ((step _).mp (b _ e))
  apply (step _).mpr
  rw [commutator_comm]
  exact (commutator_mono le_top le_rfl).trans (perfect_twice p q)

theorem unwind (n : ℕ) (e : level R (n+1) ≤ B) : R ≤ B := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (drop p a b step e)

theorem collapse [Group.IsNilpotent R] : A = ⊤ := by
  have es : ClassLE R (Group.nilpotencyClass R) := Weighted.class_iff.mpr le_rfl
  have h := unwind p a b step _ (es.le.trans bot_le)
  have c := a _ ((step _).mp h)
  apply eq_top_iff.mpr
  exact p.symm.le.trans (a _ c)

end QIso.Cross
