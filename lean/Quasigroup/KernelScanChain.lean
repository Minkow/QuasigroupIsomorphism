import Quasigroup.AdaptiveDepth

/-! Keep every nontrivial term of the derived series once. Read an absent term as the empty generating list, which also handles an initially trivial kernel. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C W : Type u} [Group C] [Group W]
    {b t : ℕ} {Q : Finset ℕ}
set_option maxHeartbeats 720000
variable {H : Subgroup G} {member : G → List G → Bool} {S T : List G}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
open NormalList

def clear (member : G → List G → Bool) (T : List G) : Bool :=
  T.all (fun g => member g [])

def chain (member : G → List G → Bool) (S : List G) (b : ℕ) : ℕ → List G → List (List G)
  | 0, _ => []
  | n+1,T =>
    if clear member T then []
    else T :: chain member S b n (derive member S b T)

def term (R : List (List G)) (i : ℕ) := (R[i]?).getD []

theorem bottom : groupOf ([] : List G) = ⊥ := by
  simp [groupOf]

include ok in
theorem clear_iff (T : List G) :
    clear member T = true ↔ groupOf T = ⊥ := by
  rw [clear,List.all_eq_true]
  simp only [ok,bottom]
  exact ⟨fun h => bot_unique ((closure_le _).mpr fun x a => h x a),
    fun e x a => e ▸ (subset_closure a : x ∈ groupOf T)⟩

structure Valid (H : Subgroup G) (b : ℕ) (R : List (List G)) : Prop where
  groups : ∀ i, groupOf (term R i) = derived H i
  active : ∀ i < R.length, derived H i ≠ ⊥
  short : ∀ i, (term R i).length ≤ b

theorem vacuous (b : ℕ) : Valid (⊥ : Subgroup G) b [] := by
  refine ⟨fun i => ?_,by simp,fun i => ?_⟩
  · simp [term,bottom,still_bot]
  · simp [term]

end QIso.KernelScan

