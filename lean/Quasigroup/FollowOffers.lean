import Quasigroup.FollowJoint
import Quasigroup.FollowGuided

/-! Guess only the names on the short list. Check both block sizes before enumeration, with no presumption that a bad target is itself small. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
namespace View
variable {g : Perm α}
variable (V : View (pos H (p::L)) Q)

variable (A B : Finset H.Orbits) (U Y : Finset V.stage.Orbits)

def pairGuide (extra : Ink α) (t : H.Offers A B V.stage U Y) :
    Guide H V.stage (A ∪ B) (U ∪ Y)
      ((mark H V.stage A U).meet ((mark H V.stage B Y).meet
        (extra.meet (specify H V.stage (H.short (A ∪ B)).get (fun i => (t i).val)))))
      (H.Kept A B) where
  src := (H.short (A ∪ B)).get
  dst i := (t i).val
  list := List.finRange (H.short (A ∪ B)).length
  fills := by
    refine Eq.trans (congrArg H.spanned ?_) (H.short_generates _)
    ext i
    rw [List.mem_toFinset,List.mem_toFinset,List.mem_map,List.mem_iff_get]
    exact ⟨fun ⟨e,_,h⟩ => ⟨e,h⟩,fun ⟨e,h⟩ => ⟨e,List.mem_finRange _,h⟩⟩
  labels i _ _ _ h := mem_singleton.symm.trans ((h.2.2.2 i).trans mem_singleton)

def absorb (extra : Ink α) (t : H.Offers A B V.stage U Y) :=
  V.guided (V.pairGuide A B U Y extra t)

def menu (m : ℕ) (extra : Ink α) : List (View (enlarged H (p::L) (A ∪ B)) Q) :=
  if U.card ≤ 2^m ∧ Y.card ≤ 2^m then
    univ.toList.map (V.absorb A B U Y extra)
  else []

theorem menu_length (m : ℕ) (extra : Ink α) :
    (V.menu A B U Y m extra).length ≤ (2^m)^(H.short (A ∪ B)).length := by
  unfold menu
  split
  next ok =>
    rw [List.length_map,length_toList,card_univ]
    exact H.options _ _ _ _ _ ok.1 ok.2
  exact Nat.zero_le _

theorem menu_sub {m : ℕ} {extra : Ink α} {D : View (enlarged H (p::L) (A ∪ B)) Q}
    (w : D ∈ V.menu A B U Y m extra) : D.live ⊆ V.live := by
  unfold menu at w
  split at w
  · obtain ⟨t,_,rfl⟩ := List.mem_map.mp w
    exact V.guided_sub (V.pairGuide A B U Y extra t)
  exact (List.not_mem_nil w).elim

theorem menu_live {m : ℕ} {extra : Ink α} (h : H.Pair m A B)
    (j : H.Arrow V.stage) (old : j.e ∈ V.live) (more : j.e ∈ extra.accepts)
    (left : A.image j.action = U) (right : B.image j.action = Y) :
    ∃ D ∈ V.menu A B U Y m extra, j.e ∈ D.live := by
  have ok : U.card ≤ 2^m ∧ Y.card ≤ 2^m := by
    rw [← left,← right]
    exact ⟨card_image_le.trans h.left,card_image_le.trans h.right⟩
  obtain ⟨t,eq⟩ := H.cover_offers A B _ U Y j left right
  rw [menu,if_pos ok]
  refine ⟨V.absorb A B U Y extra t,List.mem_map_of_mem (mem_toList.mpr (mem_univ _)),?_⟩
  apply V.guided_in (V.pairGuide A B U Y extra t) j old (by rw [image_union,left,right])
  exact ⟨(mark_iff j).mpr left,(mark_iff j).mpr right,more,
    (specify_iff j).mpr fun i => (eq i).symm⟩

end View

end QIso.Follow

