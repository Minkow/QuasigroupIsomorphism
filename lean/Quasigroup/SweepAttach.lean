import Quasigroup.SweepInsert

/-! Fixing one more root introduces no new group parameter. In a successful comparison the image of that root is disjoint from all old images. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
variable {x y : α} (hx : x ∉ A) (hy : y ∉ B)
namespace Run
variable (D : Run G A B)

def attach : Run G (insert x A) (insert y B) where
  out := D.out
  map := {
    act g h := add hx hy (D.map.act g h)
    triple := by
      intro a b c d u v w t e i j h
      rcases splitPoint i with rfl|⟨i,rfl⟩
      · rw [add_here] at h
        have k := (add hx hy (D.map.act b v)).injective
          ((add_here hx hy (D.map.act b v)).trans h)
        rw [← k,add_here,add_here]
      let z := (D.map.act b v).symm (D.map.act c w i)
      have hz := (D.map.act b v).apply_symm_apply (D.map.act c w i)
      have k : oldPoint x z = j := by
        apply (add hx hy (D.map.act b v)).injective
        rw [← h,add_old,add_old,hz]
      rw [← k,add_old,add_old,D.map.triple u v w t e i z hz.symm] }

omit [Fintype α] in
theorem attach_iff (f : Perm α) : (D.attach hx hy).Reads f ↔ D.Reads f ∧ f x = y := by
  constructor
  · rintro ⟨g,h,t⟩
    change ∀ z, (add hx hy (D.map.act g h) z).val = f z.val at t
    refine ⟨⟨g,h,fun i => ?_⟩,?_⟩
    · simpa only [add_old] using t (oldPoint x i)
    simpa only [add_here] using (t (here x A)).symm
  rintro ⟨⟨g,h,t⟩,a⟩
  refine ⟨g,h,fun z => ?_⟩
  change (add hx hy (D.map.act g h) z).val = f z.val
  rcases splitPoint z with rfl|⟨i,rfl⟩
  · rw [add_here]
    exact a.symm
  rw [add_old]
  exact t i

end Run

end QIso.Sweep

