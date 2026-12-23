import Quasigroup.FollowColor

/-! Set images determine the next known table. All earlier marks are refreshed using the same ambient permutation on both sides. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

def larger (j : H.Arrow K) {A : Finset H.Orbits} {B : Finset K.Orbits}
    (e : A.image j.action = B) : (expand H A).Arrow (expand K B) where
  e := j.e
  iso := j.iso
  carrier := by
    change j.e '' (↑(H.spanned A) : Set α) = ↑(K.spanned B)
    rw [← coe_image,j.span,e]

def refreshed (K : Stage Q) (B : Finset K.Orbits) (m : List (Finset K.Orbits)) :=
  m.map (Stage.refresh (included K B))

theorem renewed_images (j : H.Arrow K) {A : Finset H.Orbits} {B : Finset K.Orbits}
    (e : A.image j.action = B) (L : List (Page H)) :
    images (update (included H A) L) (larger j e) = refreshed K B (images L j) := by
  rw [images,update,refreshed,images,List.map_map,List.map_map]
  exact congrArg (fun f => L.map f) (funext fun p =>
    Stage.refresh_image (included H A) j (larger j e) (included K B) rfl p.mark)

structure Blueprint (C : Config P) (Q : Table α) where
  stage : Stage Q
  marks : List (Finset stage.Orbits)
  rule : Guard α
  sheet : Sweep.Problem C.stage stage
  exact : ∀ g, g ∈ rule.accepts ↔ sheet.permits g
  located : ∀ g ∈ rule.accepts, ∃ j : C.stage.Arrow stage, j.e = g ∧ images C.pages j = marks

def Blueprint.live (D : Blueprint C Q) := D.rule.accepts

namespace View

variable (V : View (pos H L) Q) (A : Finset H.Orbits) (B : Finset V.stage.Orbits)
  (extra : Request (H.spanned A))

def grow : Blueprint (enlarged H L A) Q where
  stage := expand V.stage B
  marks := refreshed V.stage B V.marks
  rule := V.rule.meet ((mark H V.stage A B).toGuard.meet extra.toGuard)
  sheet := V.sheet.advance (expand H A) (expand V.stage B) (H.contains A)
    (mark H V.stage A B) extra
  exact := by
    intro g
    rw [V.sheet.advance_iff (expand H A) (expand V.stage B) (H.contains A)
      (mark H V.stage A B) extra g,← V.exact g]
    constructor
    · rintro ⟨u,v,w⟩
      obtain ⟨j,rfl,_⟩ := V.located g u
      exact ⟨u,v,w,(larger j ((mark_iff j).mp v)).carrier⟩
    exact fun h => ⟨h.1,h.2.1,h.2.2.1⟩
  located := by
    intro g u
    obtain ⟨j,rfl,t⟩ := V.located g u.1
    have q := (mark_iff j).mp u.2.1
    exact ⟨larger j q,rfl,(renewed_images j q L).trans (congrArg (refreshed V.stage B) t)⟩

theorem grow_sub : (V.grow A B extra).live ⊆ V.live := fun _ h => h.1

theorem grow_in (j : H.Arrow V.stage) (h : j.e ∈ V.live)
    (v : A.image j.action = B) (e : j.e ∈ extra.accepts) :
    j.e ∈ (V.grow A B extra).live := ⟨h,(mark_iff j).mpr v,e⟩

end View

end QIso.Follow

