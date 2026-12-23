import Quasigroup.CosetQuery

/-! A missing target representative certifies nonexistence. Any
hit gives the new representative with the complete source subgroup. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short Glue
universe u v
variable {G : Type u} [Group G]

variable {A B : Goal G} {q : Query G} (L : Link A B q)

namespace Link
include L

theorem reach {r x : G} {S : List G} (hr : A.accepts r) (gen : groupOf S = A.source)
    (hx : B.accepts x) :
    ∃ t ∈ tour q.hom S q.bound, q.target (r*t) = true := by
  have lim : Small (groupOf S) B.source q.bound := by rw [gen]; exact L.capacity
  obtain ⟨frame,done⟩ := closed L.hom lim
  have y : r⁻¹*x ∈ groupOf S := by
    rw [gen]
    exact (A.cosets r hr x).mp (L.subset _ hx)
  obtain ⟨t,ht,hk⟩ := factor L.hom frame done y
  have back := B.source.inv_mem (raw_le L.hom done hk)
  refine ⟨t,ht,(L.target _).mpr ((B.cosets x hx _).mpr ?_)⟩
  simpa only [mul_inv_rev,inv_inv,mul_assoc] using back

theorem refine {member : G → List G → Bool} (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)
    {s : State G} (m : A.Matches s) : B.Matches (step member q s) := by
  cases s with
  | none =>
    rintro ⟨x,hx⟩
    exact m ⟨x,L.subset x hx⟩
  | some a =>
    obtain ⟨r,S⟩ := a
    obtain ⟨hr,gen⟩ := m
    have lim : Small (groupOf S) B.source q.bound := by rw [gen]; exact L.capacity
    obtain ⟨frame,done⟩ := closed L.hom lim
    simp only [step]
    split
    · rename_i missed
      rintro ⟨x,hx⟩
      obtain ⟨t,ht,ok'⟩ := L.reach hr gen hx
      exact List.find?_eq_none.mp missed t ht ok'
    rename_i t found
    have hit := List.find?_some found
    exact ⟨(L.target _).mp hit,(Short.generates ok _).trans
      (generates L.hom frame done (by rw [gen]; exact L.smaller))⟩

theorem size {S : List G} (gen : groupOf S = A.source) :
    (tour q.hom S q.bound).length ≤ q.bound ∧
    (raw q.hom S (tour q.hom S q.bound)).length ≤ 2*S.length*q.bound := by
  have lim : Small (groupOf S) B.source q.bound := by rw [gen]; exact L.capacity
  have f := (closed L.hom lim).1
  have t := lim _ f.inside f.unique
  exact ⟨t,by rw [raw_count]; exact Nat.mul_le_mul_left _ t⟩

end Link
end QIso.Schreier
