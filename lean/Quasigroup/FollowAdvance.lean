import Quasigroup.SweepGoal

/-! The extension problem uses only the old record, the two new subtables, and the additional colors and joint constraints on this edge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
variable {H' : Stage P} {K' : Stage Q} {f g : Perm α}
namespace Sheet
variable (b : Sheet H K)

variable (H' : Stage P) (K' : Stage Q) (inc : H.S ⊆ H'.S) (a : Ink α) (w : Request H'.S)

def advance : Sweep.Problem H' K' where
  ink := (b.ink.meet a).meet w.ink
  need := b.data.read.meet w.here
  inside := (b.inside.mono inc).meet w.inside

omit [Fintype α] in

theorem advance_read (f : Perm α) :
    f ∈ (b.advance H' K' inc a w).rule.accepts ↔
      (f ∈ b.data.read.accepts ∧ f ∈ w.here.accepts) ∧
        Rows H' K' ((b.ink.meet a).meet w.ink) f :=
  Iff.rfl

omit [Fintype α] in
theorem advance_iff (f : Perm α) :
    (b.advance H' K' inc a w).permits f ↔
      b.permits f ∧ f ∈ a.accepts ∧ f ∈ w.accepts ∧ f '' (H'.S : Set α) = ↑K'.S := by
  rw [Sweep.Problem.permits,b.advance_read,permits,w.split]
  constructor
  · rintro ⟨i,⟨⟨v,x⟩,t⟩,⟨u,y⟩,e⟩
    exact ⟨⟨i,v,u⟩,x,⟨t,y⟩,e.range⟩
  rintro ⟨⟨i,v,u⟩,x,⟨t,y⟩,e⟩
  exact ⟨i,⟨⟨v,x⟩,t⟩,⟨u,y⟩,from_arrow ⟨f,i,e⟩ ⟨⟨v,x⟩,t⟩⟩

omit [Fintype α] in
theorem only_new (f : Perm α) (valid : f ∈ b.data.read.accepts)
    (equal : ∀ x ∈ H.S, f x = g x) : g ∈ b.data.read.accepts :=
  b.inside equal valid

end Sheet

end QIso.Follow

