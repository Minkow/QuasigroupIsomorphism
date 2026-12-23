import Quasigroup.FollowTarget
import Quasigroup.TicketProfile

/-! Read back an arbitrary target extension from its orbit names, including when it was decoded with the supplied source size parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Outline
variable {M b j s' : ℕ} {A : Finset H.Orbits} {D' : OrbitData P H.Orbits b M}
  {vy : VeblenYoung.{u}} (U : Layout D' A s' k j vy)

theorem named_root (index : D'.index = H.index) (zero : D'.root = H.root) (x : α) :
    x ∈ D'.known ↔ x ∈ H.S := by
  change D'.index x = D'.root ↔ _
  rw [index,zero,H.root_iff]

theorem named_span (index : D'.index = H.index) (zero : D'.root = H.root) :
    H.spanned U.names = U.extension := by
  have old : (H.S : Set α) ⊆ ↑U.extension :=
    fun _ h => U.has_root ((named_root index zero _).mpr h)
  apply Subset.antisymm
  · intro x hx
    refine P.gen_le U.K1.1 ?_ (H.member.mp hx)
    intro y h
    rcases h with u|u
    · exact old ((H.root_iff _).mp u)
    obtain ⟨z,e⟩ := (U.in_names _).mp u
    rw [index] at e
    exact (P.reach_inside old U.K1.1 (H.same.mp e)).mp z.property
  intro x h
  apply H.contains_name
  exact (U.in_names _).mpr ⟨⟨x,h⟩,congrFun index x⟩

end QIso.Follow

