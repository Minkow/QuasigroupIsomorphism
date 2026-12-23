import Quasigroup.PrimeCutsRoom

/-! Derive the entire support-space budget, including the prime modulus, from the original matrix volume. No induced permutation domain is counted as an additional matrix block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

variable {d z L A : ℕ}

open Carry Wiring ExplicitPosition
variable {k h W : ℕ}

variable (P : Parameters c d z L A) (R : Space d z L A W)
  (E : ∀ i, (D i).Answer (rankCut d z))

include P R in
theorem budget (v : volume D ≤ 2^(L*d)) :
    ExplicitPosition.Budget (axes D E) (arity (slope L A W z)) (L*d) := by
  have r := P.number ((few E).trans (dimensions v))
  have m := P.fields ((degrees E).trans v)
  refine ⟨R.room,(tuple D E).le.trans ((points E).trans v),?_,
    (log_modulus D E m).trans R.fields,R.slots⟩
  apply le_trans _ R.fields
  exact_mod_cast (flat_order D E).le.trans r

abbrev lists (h : ℕ) :=
  ∀ x : rows D E, ExplicitPosition.Factor.{u,u,u}
    (component D E x.1 x.2) (axes D E x) (2^h)

omit [Fintype I] in
include P R in
theorem supports_all :
    ∃ F : lists D E (height L A W d z),
      ∀ x, (F x).slots ≤ arity (slope L A W z)+1 := by
  choose F s using entries D E (R.large P.size P.positive) (height_ok P)
  exact ⟨F,fun x => (s x).trans (Nat.le_succ _)⟩

end QIso.PrimeCuts

