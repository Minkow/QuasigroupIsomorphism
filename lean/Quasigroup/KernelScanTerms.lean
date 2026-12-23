import Quasigroup.KernelScanChain

/-! Each stored row generates its prescribed term. The last nonzero term is followed implicitly by the trivial group. -/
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

variable {R : List (List G)}

theorem Valid.prepend (h : Valid ⁅H,H⁆ b R) (eq : groupOf T = H) (nz : H ≠ ⊥)
    (small : T.length ≤ b) : Valid H b (T::R) := by
  constructor
  · rintro (_|i)
    · exact eq
    · rw [shift]
      simpa only [term,List.getElem?_cons_succ] using h.groups i
  · rintro (_|i) u
    · exact nz
    · rw [shift]
      exact h.active i (Nat.lt_of_succ_lt_succ u)
  · rintro (_|i)
    · exact small
    · simpa only [term,List.getElem?_cons_succ] using h.short i

theorem Valid.done_iff (h : Valid H b R) (i : ℕ) :
    derived H i = ⊥ ↔ R.length ≤ i := by
  refine ⟨fun m => le_of_not_gt fun u => h.active i u m,fun u => ?_⟩
  rw [← h.groups,term,List.getElem?_eq_none u,Option.getD_none,bottom]

theorem Valid.storage (h : Valid H b R) :
    (R.map List.length).sum ≤ R.length*b := by
  have v : ∀ T ∈ R, T.length ≤ b := by
    intro T ht
    obtain ⟨i,m,rfl⟩ := List.mem_iff_getElem.mp ht
    simpa only [term,List.getElem?_eq_getElem m,Option.getD_some] using h.short i
  clear h
  induction R with
  | nil => simp
  | cons T R ih =>
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,add_comm T.length]
    exact Nat.add_le_add (ih fun x hx => v x (List.mem_cons_of_mem _ hx))
      (v T List.mem_cons_self)

end QIso.KernelScan

