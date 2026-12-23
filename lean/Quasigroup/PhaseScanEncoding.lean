import Quasigroup.PhaseScanCriterion

/-! Encoding a potential by its differences on the input list. The zero of the potential is irrelevant. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

def encode (x : X) (S : List G) (f : X → ZMod n) : List (ZMod n) :=
  S.map (fun g => f (g • x) - f x)

omit [NeZero n] in
theorem Compatible.increments {f : X → ZMod n} (h : Compatible x S L f)
    (e : S.length = L.length) : encode x S f = L := by
  induction S generalizing L with
  | nil => exact (List.eq_nil_of_length_eq_zero e.symm).symm
  | cons g S ih =>
    cases L with
    | nil => simp at e
    | cons a L =>
      have u : f (g • x) = a + f x :=
        h (g,Multiplicative.ofAdd a) (List.mem_cons_self ..) x (start (g::S) x)
      have t : Compatible x S L f := fun p hp y hy =>
        h p (List.mem_cons_of_mem _ hp) y (enter hy)
      change (f (g • x) - f x) :: encode x S f = _
      rw [u,add_sub_cancel_right,ih t (Nat.succ.inj e)]

omit [NeZero n] in
theorem encoded {p : Mark G n} {f : X → ZMod n}
    (h : p ∈ marks S (encode x S f)) : p.1 ∈ S ∧ p.2.toAdd = f (p.1 • x) - f x := by
  induction S with
  | nil => simp [marks,encode] at h
  | cons g S ih =>
    change p ∈ (g,Multiplicative.ofAdd (f (g • x) - f x)) :: marks S (encode x S f) at h
    rcases List.mem_cons.mp h with rfl | m
    · exact ⟨List.mem_cons_self ..,rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (ih m).1,(ih m).2⟩

end QIso.PhaseScan

