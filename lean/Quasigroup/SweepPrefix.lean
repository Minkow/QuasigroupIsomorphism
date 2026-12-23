import Quasigroup.SweepPortion

/-! Preservation of a generated prefix needs multiplication on the larger local table only. No ambient isomorphism or independent choice of target representatives is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
open Agenda
variable {I : Type v}
namespace Names
variable (src : I → H.Orbits) (dst : I → K.Orbits)
  {a : Ink α} (r : Rows H' K' a f) (old : f '' (H.S : Set α) = ↑K.S)
  (proper : ∀ i, point H src i ∈ H'.S →
    K.index (f (point H src i)) = dst i)

include r
omit [Fintype α] in
theorem partial_image (l : P.gen A ⊆ ↑H'.S) : f '' (P.gen A) = Q.gen (f '' A) := by
  apply Set.Subset.antisymm
  · have closed : P.Closed (P.gen A ∩ f ⁻¹' Q.gen (f '' A)) := by
      intro x y h i
      refine ⟨P.gen_closed A h.1 i.1,?_⟩
      change f (P.mul x y) ∈ Q.gen (f '' A)
      rw [r.product _ (l h.1) _ (l i.1)]
      exact Q.gen_closed _ h.2 i.2
    rintro _ ⟨x,hx,rfl⟩
    exact (P.gen_le closed (fun y hy => ⟨P.seed A hy,Q.seed _ ⟨y,hy,rfl⟩⟩) hx).2
  refine Q.gen_le ?_ (Set.image_mono (P.seed A))
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨_,P.gen_closed _ hx hy,r.product _ (l hx) _ (l hy)⟩

include old proper
theorem image (l : List I) (within : (portion H src l).S ⊆ H'.S) :
    f '' ((portion H src l).S : Set α) = ↑(portion K dst l).S := by
  induction l with
  | nil => rwa [nil,nil]
  | cons i l ih =>
    have tail := ih ((mono H src (List.subset_cons_of_subset _ (List.Subset.refl _))).trans within)
    have u := inserting H src l i (point_in H src i)
    have v := proper i (within (appears H src List.mem_cons_self))
    have b := inserting K dst l i v
    have inside := u.subset.trans (show ((portion H src (i::l)).S : Set α) ⊆ ↑H'.S from within)
    rw [← u,partial_image r inside,Set.image_insert_eq,tail,b]

theorem restrict (l : List I) (within : (portion H src l).S ⊆ H'.S) :
    Rows (portion H src l) (portion K dst l) a f :=
  ⟨image src dst r old proper l within,fun _ i _ j => r.product _ (within i) _ (within j),
    fun _ h => r.labels _ (within h)⟩

end Names

end QIso.Sweep

