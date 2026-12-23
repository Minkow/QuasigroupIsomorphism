import Quasigroup.ReturnCapDecide

/-! A computable reference filter for the whole quotient equation. A cap on cosets modulo the translation subgroup suffices. Its index may be too large for the fast regime. -/
set_option autoImplicit false
namespace QIso.ReturnCap
open Shifts Short Schreier Glue Gluing
universe u v w t r l
variable {G : Type u} [Group G] {I : Type v} {R : Type w} [AddCommGroup R]
    {X : Type r} [Finite X] {b : ℕ}
set_option maxHeartbeats 720000

variable {N : Subgroup G} {A : Type t} [AddCommGroup A] {P : Action G I A R}
    {K : Type l} {D : K → Type*} [∀ k, AddCommGroup (D k)] {φ : ∀ k, R →+ D k}
    (d : P.Layer N) (seen : Reads X (fun g : N => P.offset g.val))

variable [DecidableEq R] (bound : Nat.card X ≤ b) {L : List I} (all : ∀ i, i ∈ L)
    {T : List N} (gen : groupOf T = ⊤) {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

def query (P : Action G I A R) (N : Subgroup G) (T : List N) (L : List I) (b : ℕ)
    (member : G → List G → Bool) (a c : I → R) (m : ℕ) : Query G :=
  ⟨accepts P N T L b member a a,accepts P N T L b member a c,m⟩

variable [N.Normal] {m : ℕ} (width : Small ⊤ N m)
include d seen bound all gen ok width

theorem legal (a c : I → R) : letI := P.linearAll
    Link (initial ⊤) ((P.allPatch a).congruence (d.quiet.stable (P.allPatch a)) (c-a))
      (query P N T L b member a c m) := by
  letI := P.linearAll
  have base (g : G) : P.Equation a a g ↔
      g ∈ ((P.allPatch a).congruence (d.quiet.stable (P.allPatch a)) (c-a)).source := by
    rw [d.equation,sub_self]
    change (P.allPatch a).error g - 0 ∈ d.quiet.image (P.allPatch a) ↔
      (P.allPatch a).error g ∈ d.quiet.image (P.allPatch a)
    rw [sub_zero]
  refine ⟨fun _ _ => Subgroup.mem_top _,le_top,
    fun g => (accepts_iff d seen bound all gen ok a a g).trans (base g),
    fun g => (accepts_iff d seen bound all gen ok a c g).trans (d.equation a c g),?_⟩
  intro W sub sep
  apply width W sub
  refine sep.imp (fun {g y} t e => t ((base _).mp ?_))
  rw [Action.Equation,d.at_kernel e,sub_self,map_zero]
  obtain ⟨u,h⟩ := d.offset _ e
  rw [h,Action.project]
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨u,rfl⟩

def filter (a c : I → R) : Schreier.Filter (P.Equation a c) where
  tests := [query P N T L b member a c m]
  works := by
    letI := P.linearAll
    intro mem good s g
    have t := (legal d seen bound all gen ok width a c).restricted good s
      (fun _ _ => Subgroup.mem_top _) g
    exact t.trans (and_congr_right fun _ => (d.equation a c g).symm)

end QIso.ReturnCap

