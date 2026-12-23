import Quasigroup.SearchAdvance

/-! One iteration of the centralizer search. Stop with a proved
quotient bound, restart at a larger abelian group, or shrink the centralizer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

variable {s : Source J G b}

open Linear
variable [Finite J] [Finite G] [Finite Q] [IsSolvable Q] [Finite M] [Nontrivial M]
    (d : Stage s π R T) (rep : s.image V = π.ker)
    (sur : Function.Surjective π) (size : Cross.Small M p a)
    (free : FreeOn ρ π.ker) (bound : Nat.card π.ker ≤ N)
    (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ π.ker)

structure Growth (s : Source J G b) (Z : Subgroup G) (W : List J) : Prop where
  normal : (s.image W).Normal
  ab : s.image W ≤ cent (s.image W)
  bigger : Z < s.image W
  short : W.length ≤ b

inductive Event (J : Type r)
  | stop
  | grow (next : List J)
  | cut (next : List J)

def Source.event (s : Source J G b) (test : G → Bool) (N a : ℕ) (V T : List J) : Event J :=
  if s.dark test T then .stop else
  let S := s.candidate test V T
  let Y := s.central N S S
  if s.dark test Y then
    let W := s.chooseList test a V S
    if s.abelianTest W then .grow W else .cut (s.advance N a T W)
  else .grow Y

def Event.Valid (s : Source J G b) (π : G →* Q) (a : ℕ) (T : List J) : Event J → Prop
  | .stop => Nat.card Q ≤ (a*a)^10
  | .grow W => Growth s π.ker W
  | .cut Y => groupOf Y < groupOf T ∧ ∃ R, Stage s π R Y

include d rep sur size free bound ok in
theorem event_ok : Event.Valid s π a T (s.event test N a V T) := by
  unfold Source.event
  by_cases h : s.dark test T = true
  · rw [if_pos h]
    exact d.done sur free test ok h size
  rw [if_neg h]
  let S := s.candidate test V T
  let Y := s.central N S S
  have c : Candidate s π R S := d.candidate rep test ok h
  have y : s.image Y = middle (s.image S) := s.computes_middle bound c.ab
  dsimp only
  by_cases k : s.dark test Y = true
  · rw [if_pos k]
    let W := s.chooseList test a V S
    have small : middle (s.image S) ≤ π.ker := y.ge.trans ((s.dark_le ok Y).mp k)
    have w : Chosen s π R W N a := c.chosen rep sur size free bound test ok small
    by_cases good : s.abelianTest W = true
    · rw [if_pos good]
      exact (⟨w.normal,(s.abelianTest_iff _).mp good,w.larger,w.short⟩ : Growth s π.ker W)
    rw [if_neg good]
    have bad := mt (s.abelianTest_iff _).mpr good
    exact ⟨decrease d w bad,_,advance d w sur bad⟩
  rw [if_neg k]
  haveI := c.norm
  change Growth s π.ker Y
  refine ⟨?_,?_,lt_of_le_not_ge (c.central.trans_eq y.symm) (mt (s.dark_le ok Y).mpr k),
    s.central_short ..⟩
  · rw [y]; infer_instance
  rw [y]; exact middle_ab _

end QIso.Soluble.Search
