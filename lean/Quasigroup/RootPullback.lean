import Quasigroup.RootAction

/-! A fixed representative reduces a comparison between different
roots to one stabilizer. The theorem quantifies over base images, so
the same reduction holds after imposing another base constraint. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

open Finset Module
variable (S : Slots N p) [DecidableEq I] (R : Finset I)

namespace Slots

omit [DecidableEq I] in
theorem same {g h : G} (e : π g = π h) : S.back g = S.back h := by
  obtain ⟨x,rfl⟩ := N.fiber g h e
  rw [S.mul,S.fixed,Function.comp_id]

theorem cancel {u h : G} (e : R.image (S.back h) = R.image (S.back u)) :
    u⁻¹*h ∈ S.stabilizer (R.image (S.back u)) := by
  change (R.image (S.back u)).image (S.back (u⁻¹*h)) = R.image (S.back u)
  rw [image_image,← S.mul,mul_inv_cancel_left,e]

end Slots

namespace Laws
variable (U : Laws N L) [DecidableEq J] (a : ℕ)

def affine (u : G) (v : Space L.D) := U.err u + U.onD u v

theorem forward (u : G) (v : Space L.D) :
    U.position u '' marked L a (R.image (S.back u)) v = marked L a R (U.affine u v) := by
  letI := U.act
  letI := U.scalar
  have e := U.patch.graph_test u v (U.affine u v)
    (Y := listed L.boundary a (R.image (S.back u))) (U := listed L.boundary a R)
    (U.images S u a R)
  exact e.mpr (fun l _ => by
    rw [Patch.defect,U.patch_err]
    change l (U.affine u v - U.affine u v) = 0
    rw [sub_self,map_zero])

theorem backward (u : G) (w : Space L.D) :
    U.position u⁻¹ '' marked L a R w =
      marked L a (R.image (S.back u)) (U.affine u⁻¹ w) := by
  have e := U.forward S (R.image (S.back u)) a u⁻¹ w
  rw [image_image,← S.mul,mul_inv_cancel,S.id,image_id] at e
  exact e

theorem pullback (u h : G) (v w : Space L.D) :
    U.position h '' marked L a (R.image (S.back u)) v = marked L a R w ↔
      U.position (u⁻¹*h) '' marked L a (R.image (S.back u)) v =
        marked L a (R.image (S.back u)) (U.affine u⁻¹ w) := by
  rw [← (Set.image_injective.mpr (U.position u⁻¹).injective).eq_iff,
    U.backward S R a u w,Set.image_image,map_mul]
  rfl

theorem projected (u : G) (b : B) (v w : Space L.D) :
    (∃ h : G, π h = b ∧ R.image (S.back h) = R.image (S.back u) ∧
        U.position h '' marked L a (R.image (S.back u)) v = marked L a R w) ↔
    ∃ q : S.Over (R.image (S.back u)),
      S.base _ q = (π u)⁻¹*b ∧
      U.onQuotient S _ a q '' paint L a (R.image (S.back u)) v =
        paint L a (R.image (S.back u)) (U.affine u⁻¹ w) := by
  constructor
  · rintro ⟨h,hb,r,matchGraph⟩
    let s : S.stabilizer (R.image (S.back u)) := ⟨u⁻¹*h,S.cancel R r⟩
    refine ⟨S.proj _ s,?_,(U.comparison S _ a s v _).mpr ((U.pullback S R a u h v w).mp matchGraph)⟩
    change π (u⁻¹*h) = _
    rw [map_mul,map_inv,hb]
  rintro ⟨q,hb,matchGraph⟩
  obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective (S.hidden (R.image (S.back u))) q
  change π s.val = _ at hb
  refine ⟨u*s.val,by rw [map_mul,hb,mul_inv_cancel_left],?_,?_⟩
  · rw [S.mul,← image_image]
    exact s.property
  rw [U.pullback S R a u,inv_mul_cancel_left]
  exact (U.comparison S _ a s v _).mp matchGraph

end Laws
end QIso.Glue.Active
