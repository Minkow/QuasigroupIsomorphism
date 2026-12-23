import Quasigroup.PassRename
import Quasigroup.SceneChange

/-! Both line inequalities survive transport. In particular the
upper bound counts distinct directions, not representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Rename
open Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {R : Rank X} {N : Rank Y} (u : R.Rename N)
    {h K M l r n : ℕ}

theorem inner_eq (S : Finset X) (x y : X) :
    (R.interiors S x y).image u.sets = N.interiors (S.image u.e) (u.e x) (u.e y) := by
  have e : (univ.filter (R.Interior S x y)).image u.e =
      univ.filter (N.Interior (S.image u.e) (u.e x) (u.e y)) := by
    apply Marked.filtered u.e
    intro a
    refine ⟨u.inner,fun i => ?_⟩
    simpa [symm,image_image] using u.symm.inner i
  rw [interiors,interiors,← e,image_image,image_image]
  exact congrArg (fun f => (univ.filter (R.Interior S x y)).image f)
    (funext (u.relabel S))

include u

theorem narrow (p : R.Narrow K l) : N.Narrow K l := by
  intro S hs x y a
  have k := (u.symm.apart _ _ _).mp a
  have z := p _ (card_image_le.trans hs) _ _ k
  rw [← u.symm.inner_eq S x y,card_image_of_injective _ u.symm.sets.injective] at z
  exact z

omit [Fintype X] [Fintype Y] in
theorem wide (p : R.Wide h K M l) : N.Wide h K M l := by
  intro S E inc cap size x hx y hy ap
  obtain ⟨v,t,len,free,g⟩ := p _ _ (image_mono u.e.symm inc)
    ((Nat.add_le_add_right card_image_le _).trans cap) (card_image_le.trans size)
    _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) ((u.symm.apart _ _ _).mp ap)
  refine ⟨v.map u.e,u.e ∘ t,by simpa using len,?_,?_⟩
  · simpa [image_image] using (u.free _ _).mp free
  rw [u.send_list]
  simpa [symm,image_union,image_image] using u.fan g

theorem all_rank : R.r univ = N.r univ := by
  rw [u.rank]
  congr 1
  ext
  simp

def scene (D : R.Scene h r n) : N.Scene h r n :=
  ⟨D.K,D.M,D.l,D.support,D.window,D.positive,u.wide D.wide,u.narrow D.narrow,
    D.room.trans_eq u.all_rank,D.steps,D.capacity⟩

end QIso.Geometry.Rank.Rename
