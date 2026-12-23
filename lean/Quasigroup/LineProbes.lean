import Quasigroup.ProbeFormat

/-! For a fixed component, read its name from one endpoint in the
first test and from the independent component parameter in the second. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Probe
open Finset Prefix Rank
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {Q : Rank X} {C b k : ℕ}

theorem Passed.ends_at (h : Passed Q k b C) (x : X) :
    FixedEnds Q (inclusion (Q.part (2*k) x)) C b := by
  intro a t j l hj ht
  let form : Kind b C := .inr (false,⟨j,by omega⟩,⟨l+1,by omega⟩)
  have e : Q.part (2*k) a.val = Q.part (2*k) x :=
    (mem_part.mp a.property).part_eq.symm
  have rule := h form [a.val,t.val] rfl
  change Captures C 2 j Q [a.val,t.val].toFinset
    (ends Q (Q.part (2*k) a.val) a.val t.val (l+1-1)) at rule
  rw [e,Nat.add_sub_cancel,ends_value,List.toFinset_cons,List.toFinset_cons,List.toFinset_nil] at rule
  refine ⟨2,by decide,?_⟩
  rw [image_insert,image_singleton]
  exact rule

theorem Passed.base_at (h : Passed Q k b C) (x : X) :
    FixedBase Q (inclusion (Q.part (2*k) x)) C b := by
  intro B t l free len ht
  let i := inclusion (Q.part (2*k) x)
  let form : Kind b C := .inr (true,⟨B.card,by omega⟩,⟨l+1,by omega⟩)
  have e : Q.part (2*k) t.val = Q.part (2*k) x :=
    (mem_part.mp t.property).part_eq.symm
  have rule := h form (t.val :: B.toList.map i)
    (by change _ = B.card+1; simp)
  change Captures C (B.card+1) 2 Q (t.val :: B.toList.map i).toFinset
    (base Q (Q.part (2*k) t.val) (B.toList.map i) (l+1-1)) at rule
  rw [e,Nat.add_sub_cancel,base_value _ _ _ _ free,List.toFinset_cons,Rank.list_image,
    toList_toFinset] at rule
  rw [image_insert]
  exact rule

end QIso.Geometry.Probe
