import Quasigroup.CutPull

/-! Restrict along an injective change of representation. The restricted map is a bijection and agrees with the original action in the ambient group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Subgroup
universe u v w z
open Cut
variable {N : Type u} [Group N] {D : Type v} [Group D] {W : Type w} [Group W]
  {f : N →* W} {g : D →* W}

theorem factor (i : Function.Injective f) (j : Function.Injective g) (s : g.range ≤ f.range) :
    ∃ S : Section N D, Function.Injective S.map ∧
      S.domain.index = g.range.relIndex f.range ∧ ∀ a : S.domain, g (S.map a) = f a := by
  let e := (MonoidHom.ofInjective j).symm
  have inj : Function.Injective (pullMap f g.range e) := by
    intro a b t
    exact Subtype.ext (i (congrArg Subtype.val (e.injective t)))
  have onto : Function.Surjective (pullMap f g.range e) := by
    intro b
    obtain ⟨a,u⟩ := s (g.rangeRestrict b).property
    let x : g.range.comap f := ⟨a, show f a ∈ g.range from u.symm ▸ (g.rangeRestrict b).property⟩
    refine ⟨x,?_⟩
    change e (restrictMap f g.range x) = _
    rw [show restrictMap f g.range x = e.symm b from Subtype.ext u,e.apply_symm_apply]
  have k : IsSolvable (pullMap f g.range e).ker := by
    rw [(MonoidHom.ker_eq_bot_iff _).mpr inj]
    infer_instance
  refine ⟨⟨_,_,onto,k⟩,inj,index_comap g.range f,?_⟩
  exact fun a => congrArg Subtype.val (e.symm_apply_apply (restrictMap f g.range a))

end QIso.Trim

