import Quasigroup.ScenePatch

/-! The field order, rank and pair counts of the original alphabet. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene.Seeds
open Finset Projective Entropy
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n C s : ℕ}
    {D : R.Scene h r n} (A : D.Seeds) (vy : VeblenYoung.{u}) (wide : 10 ≤ r)

include vy wide in
theorem order_bound (fit : 4*h+4 ≤ n) (line : D.l + 2 < C^3) : A.frame.q < 2*C^3 := by
  obtain ⟨P,sz,high,on⟩ := A.support_lift (empty_subset _) (by simp)
  have m : P.card ≤ r := sz.trans wide
  obtain ⟨K,k,V,g,t,⟨F⟩⟩ := D.model_exists vy m high
  obtain ⟨x,hx,y,hy,ab⟩ := input_pair high
  haveI : Finite K := F.scalars_finite hx hy ab
  haveI : Finite V := F.vectors_finite hx hy ab
  letI : Fintype K := Fintype.ofFinite K
  letI : Field K := littleWedderburn K
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have sub : A.fixed ⊆ D.pointsOn P := fun d hd =>
    mem_filter.mpr ⟨mem_univ _,on d (mem_union_left _ hd)⟩
  exact (F.asPatch A m sub).order.ge.trans_lt (F.field_order fit hx hy ab line)

theorem originals : (A.world vy wide).O.card = D.originalsSet.card := D.roots_card

theorem short_pairs : (A.world vy wide).p2.card ≤ D.pairSet.card := by
  let W := A.world vy wide
  letI := Fintype.ofFinite (R.Code h r)
  have sub : W.p2.image Dot.val ⊆ D.pairSet := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨S,s,c,dep⟩ := (mem_filter.mp ha).2
    obtain ⟨P,sz,on⟩ := D.lift_roots s
    have eq : D.joint.Has (S.image Dot.repr) a.repr := (simple_has _ _).mp dep
    have h : D.OnPair a.repr := by
      refine ⟨P,sz.trans c,a.live,eq.replace ?_⟩
      intro x hx
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
      exact (on d hd).2
    exact mem_image.mpr ⟨a.repr,mem_filter.mpr ⟨mem_univ _,h⟩,a.exact_label⟩
  exact (card_image_of_injective W.p2 Dot.val_inj).ge.trans (card_le_card sub)

theorem room (fit : 400*s+10 ≤ n) : (A.world vy wide).atlas.Room s :=
  (A.world vy wide).room (fit.trans D.root_rank)

theorem alphabet_size :
    Fintype.card (A.world vy wide).Letter = 1 + (A.frame.q-1) * D.originalsSet.card := by
  rw [World.letters,A.originals]

theorem sums :
    Nat.card (Set.range (World.code (W := A.world vy wide))) ≤
      1 + (A.frame.q - 1) * D.pairSet.card :=
  (A.world vy wide).pair_card.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (A.short_pairs vy wide)) _)

end QIso.Geometry.Rank.Scene.Seeds
