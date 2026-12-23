import Quasigroup.SceneRename

/-! The two-point direction set is an image of all the codes that lie
on at least one original pair. Its size and the individual direction
fibres are invariant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Rename
open Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    [Fintype X] [Fintype Y] {R : Rank X} {N : Rank Y} (u : R.Rename N)
    {h r n : ℕ} (D : R.Scene h r n) (E : N.Scene h r n)

theorem fibres (d : Set (R.Code h r)) :
    (D.sources d).image u.e = E.sources ((u.jointMap D E).sets d) := by
  ext y
  obtain ⟨x,rfl⟩ := u.e.surjective y
  simp [Scene.sources,← u.active_eq,← u.labels D E]

theorem points (S : Finset X) :
    (S.image D.point).image (u.jointMap D E).e = (S.image u.e).image E.point := by
  rw [image_image,image_image]
  exact congrArg (fun f => S.image f) (funext (u.point D.supply E.supply))

theorem flat (S : Finset X) (c : R.Code h r) :
    D.InFlat S c ↔ E.InFlat (S.image u.e) ((u.jointMap D E).e c) := by
  unfold Scene.InFlat
  rw [← u.points D E]
  exact and_congr ((u.jointMap D E).live _) ((u.jointMap D E).has _ _)

theorem pair (c : R.Code h r) :
    D.OnPair c ↔ E.OnPair ((u.jointMap D E).e c) := by
  constructor
  · rintro ⟨S,size,q⟩
    exact ⟨_,card_image_le.trans size,(u.flat D E _ _).mp q⟩
  rintro ⟨T,size,q⟩
  refine ⟨T.image u.e.symm,card_image_le.trans size,(u.flat D E _ _).mpr ?_⟩
  simpa [image_image] using q

theorem pairs : D.pairSet.image (u.jointMap D E).sets = E.pairSet := by
  letI := Fintype.ofFinite (R.Code h r)
  letI := Fintype.ofFinite (N.Code h r)
  rw [Scene.pairSet,Scene.pairSet]
  rw [← Marked.filtered (u.jointMap D E).e (u.pair D E),image_image,image_image]
  exact congrArg (fun f => (univ.filter D.OnPair).image f)
    (funext ((u.jointMap D E).origin))

end QIso.Geometry.Rank.Rename
