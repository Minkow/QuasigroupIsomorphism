import Quasigroup.FollowSheet

/-! A color constant on each old subtable needs only a one-bit comparison. A successful comparison copies the old coset verbatim. -/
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

def reject (S : Finset α) : Pack S where
  out := none
  short := by simp [Tiny]
  tight := by simp [Raw]
  closed := by simp [Consistency.Closed,Reads,Raw]

def retain (a : Ink α) (e : Prop)
    (c : ∀ x ∈ H.S, ∀ y ∈ K.S, a.fit x y ↔ e) : Sheet H K where
  ink := b.ink.meet a
  data := if e then b.data else reject H.S
  check := by
    intro f h
    split at h
    next t =>
      have u := b.check _ h
      exact ⟨u.range,u.product,fun x i =>
        ⟨u.labels x i,(c x i _ ((u.carries _).mp i)).mpr t⟩⟩
    simp [Pack.read,reject,Reads,Raw] at h

theorem retain_iff (a : Ink α) (e : Prop)
    (c : ∀ x ∈ H.S, ∀ y ∈ K.S, a.fit x y ↔ e) (f : Perm α) :
    (b.retain a e c).permits f ↔ b.permits f ∧ f ∈ a.accepts := by
  rw [permits,permits]
  change (P.Iso Q f ∧ (f ∈ b.ink.accepts ∧ f ∈ a.accepts) ∧
    f ∈ (if e then b.data else reject H.S).read.accepts) ↔ _
  constructor
  · rintro ⟨t,⟨v,w⟩,h⟩
    split at h
    · exact ⟨⟨t,v,h⟩,w⟩
    simp [Pack.read,reject,Reads,Raw] at h
  rintro ⟨⟨t,v,h⟩,w⟩
  obtain ⟨x,i⟩ := H.present
  have u := (c x i _ (((b.check _ h).carries x).mp i)).mp ((a.test _).mp w x)
  rw [if_pos u]
  exact ⟨t,⟨v,w⟩,h⟩

end Sheet

end QIso.Follow

