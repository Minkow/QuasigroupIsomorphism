import Quasigroup.PrimeCutsTogether

/-! One simultaneous depth for the last derived subgroups, bounded by the square of the total binary size. This depth concerns the local groups, before lifting back to their common source. -/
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

theorem original_order (D : Input G) (small : D.p^D.d ≤ 2^a) :
    Nat.card D.X ≤ 2^(a*a) := by
  have s : Cross.Small D.V D.p a := ⟨D.exp,D.size.le.trans small⟩
  letI := Cross.finite_end D.V
  let f : D.X → AddMonoid.End D.V := fun x => (SmallSlot.action D.X D.V x).toAddMonoidHom
  have h : Function.Injective f := fun x y eq =>
    D.faithful (AddEquiv.ext fun z => DFunLike.congr_fun eq z)
  exact (Nat.card_le_card_of_injective f h).trans s.end_size.size

def last (B : ∀ i, (D i).Answer l) (a : ℕ) (i : I) :=
  derived (⊤ : Subgroup (B i).cut.domain) (a*a)

variable {D} (m : volume D ≤ 2^a)
include m in
theorem last_perfect [Finite G] (i : I) : Perfect (last D B a i) := by
  apply Separation.stable
  rw [Subgroup.card_top]
  apply (Nat.card_le_card_of_injective _ (B i).cut.domain.subtype_injective).trans_lt
  apply (original_order _ ((one D i).trans m)).trans_lt
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

variable (e : Function.Injective (fun i => (D i).p)) (r : 43 ≤ l)
  (w : a^8 < 2^((l-14)/2))

include r w in
omit [Fintype I] in
theorem last_full (i : I) : (last D B a i).map (B i).cut.map = ⊤ :=
  residue_full _ (B i).cut.onto ((B i).isolated r w).perfect _

include m e r w in
theorem last_together [Finite G] :
    Subgroup.pi Set.univ (last D B a) ≤ (views (projections D B)).range :=
  simultaneous B m e r w _ (last_perfect B m)

end QIso.PrimeCuts

