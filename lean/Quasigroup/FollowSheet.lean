import Quasigroup.FollowRequest
import Quasigroup.FollowPack

/-! A persistent partial answer. The next operation reads the previous answer solely through its finite coset description. -/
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

structure Sheet (H : Stage P) (K : Stage Q) where
  ink : Ink α
  data : Pack H.S
  check : ∀ f ∈ data.read.accepts, Rows H K ink f

namespace Sheet
variable (b : Sheet H K)

omit [Fintype α] in
theorem inside : b.data.read.On H.S := b.data.supported

def permits (f : Perm α) := P.Iso Q f ∧ f ∈ b.ink.accepts ∧ f ∈ b.data.read.accepts

theorem done (e : H.S = univ) (f : Perm α) :
    b.permits f ↔ f ∈ b.data.read.accepts := by
  refine ⟨fun h => h.2.2,fun h => ?_⟩
  have all (x : α) : x ∈ H.S := e.symm ▸ mem_univ x
  have t := b.check _ h
  exact ⟨fun x y => t.product _ (all x) _ (all y),
    (b.ink.test _).mpr fun x => t.labels _ (all x),h⟩

end Sheet

end QIso.Follow

