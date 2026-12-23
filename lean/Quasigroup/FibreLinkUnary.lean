import Quasigroup.FibreLinkAxis

/-! Assemble one common lift by taking the i-th coordinate from the lift chosen for i. Different rows still use their own witnesses. The converse gives both directions of coverage even when several slots are trivial. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
variable {K : I → Type u} [∀ i, Group (K i)] {p : H →* G} (D : Extension K p)
  (B : Extension.Tests p J)
theorem patch (r : H) (f : I → H) (base : ∀ i, p (f i) = p r)
    (hit : ∀ i, At D B i (f i)) : ∃ s ∈ D.unaryTest B, p s = p r := by
  choose z hz using fun i => (D.adjust r (f i)).mp (base i).symm
  let x : ∀ i, K i := fun i => z i i
  refine ⟨r*D.shift x,fun i j => ?_,by rw [map_mul,D.projected,mul_one]⟩
  obtain ⟨h,e,v⟩ := hit i j
  have eq := (base i).symm.trans (D.same_base v)
  obtain ⟨y,rfl⟩ := (D.adjust r h).mp eq
  rw [hz,D.same_iff] at v
  exact ⟨_,e,(D.same_iff _ _ _ _).mpr v⟩

theorem unary [Nonempty I] (m : D.Respects) (g : G) :
    (axes D B).covers g ↔ g ∈ p '' D.unaryTest B := by
  constructor
  · intro t
    have v (i : I) : ∃ r, p r = g ∧ At D B i r := by
      obtain ⟨_,r,e,_,h⟩ := t.1 i
      exact ⟨r,e,h⟩
    choose f a b using v
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨s,h,t⟩ := patch D B (f i) f (fun j => (a j).trans (a i).symm) b
    exact ⟨s,h,t.trans (a i)⟩
  rintro ⟨r,h,rfl⟩
  constructor
  · intro i
    obtain ⟨j,q⟩ := Route.target m r i
    exact ⟨j,r,rfl,q,h i⟩
  intro j
  obtain ⟨i,q⟩ := Route.source m r j
  exact ⟨i,r,rfl,q,h i⟩
end QIso.FibreLink

