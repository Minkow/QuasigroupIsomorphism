import Quasigroup.NameBoardShot

/-! Test stability only on generators and build the induced action on distinct entries of the supplied list. There is no Fintype hypothesis on the ambient type. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000

variable {X : Type u} [MulAction G X] [DecidableEq X]
    (S : List G) (D : List X)

def check := S.all fun g => D.all fun x => decide (g • x ∈ D)

theorem check_iff : check S D = true ↔ Records.Stable S D := by
  simp only [check,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro test
    have keep : groupOf S ≤ Records.keeps G D.toFinset := by
      apply (Subgroup.closure_le _).mpr
      intro g hg
      apply Records.onto _ _ rfl
      intro x hx
      exact List.mem_toFinset.mpr (test g hg x (List.mem_toFinset.mp hx))
    intro g hg x hx
    exact List.mem_toFinset.mp ((keep hg x).mp (List.mem_toFinset.mpr hx))
  intro h g hg
  exact h g (Subgroup.subset_closure hg)

def part (inv : Records.Stable S D) : MulAction (groupOf S) (↥D.toFinset) where
  smul g x := ⟨g.val • x.val,List.mem_toFinset.mpr
    (inv g.val g.property x.val (List.mem_toFinset.mp x.property))⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g.val h.val x.val)

theorem part_size : Nat.card (↥D.toFinset) ≤ D.length := by
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact D.toFinset_card_le

end QIso.NameBoard

