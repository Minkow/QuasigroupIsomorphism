import Quasigroup.FibreNodeTags

/-! Substitute arbitrary lifts with the same marks before a refinement step. The very same intermediate lift can then be used on both sides. No simultaneous choice for different rows is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreNode
open Consistency Glue Glue.Active Equiv
universe u
variable {I G H J X : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} (B : Extension.Tests π J)
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000
namespace Tags
variable (M : Tags D X)

variable {g : G} {i j : I} {a b r : H} {x y : X} {n : ℕ}

theorem enter (e : π r = g) (u : M.At i x g a) (v : M.At j y g b)
    (w : stage (D.relation B r) n i j a b) : M.Cell B n i j x y g := by
  have h : D.relation B r = D.relation B a := by
    unfold Extension.relation
    rw [e,u.1]
  exact ⟨a,b,u,v,h ▸ w⟩

theorem change_lifts (e : π r = g) (u : M.At i x g a) (v : M.At j y g b)
    (w : M.Cell B n i j x y g) : stage (D.relation B r) n i j a b := by
  induction n generalizing i j a b x y with
  | zero =>
    refine ⟨e.trans u.1.symm,e.trans v.1.symm,fun l => ?_⟩
    obtain ⟨d,s,t,h⟩ := M.initial B w l
    exact ⟨d,s.1.trans e.symm,h,M.agree s u,M.agree t v⟩
  | succ n ih =>
    obtain ⟨c,d,uc,vd,w⟩ := w
    refine ⟨ih u v ⟨c,d,uc,vd,w.1⟩,fun k => ?_⟩
    obtain ⟨f,h,l⟩ := w.2 k
    have z : M.At k (M.tag k f) g f := ⟨(D.base_at B h).2.symm.trans uc.1,rfl⟩
    exact ⟨f,ih u z (M.enter B uc.1 uc z h),ih z v (M.enter B uc.1 z vd l)⟩

theorem update : M.Cell B (n+1) i j x y g ↔
    M.Cell B n i j x y g ∧ ∀ k, ∃ z, M.Cell B n i k x z g ∧ M.Cell B n k j z y g := by
  constructor
  · rintro ⟨a,b,u,v,w⟩
    refine ⟨⟨a,b,u,v,w.1⟩,fun k => ?_⟩
    obtain ⟨f,h,l⟩ := w.2 k
    have z : M.At k (M.tag k f) g f := ⟨(D.base_at B h).2.symm.trans u.1,rfl⟩
    exact ⟨_,M.enter B u.1 u z h,M.enter B u.1 z v l⟩
  · rintro ⟨⟨a,b,u,v,w⟩,h⟩
    refine ⟨a,b,u,v,w,fun k => ?_⟩
    obtain ⟨z,p,q⟩ := h k
    obtain ⟨c,d,hc,t,rp⟩ := p
    exact ⟨d,M.change_lifts B u.1 u t ⟨c,d,hc,t,rp⟩,
      M.change_lifts B u.1 t v q⟩
end Tags

end QIso.FibreNode

