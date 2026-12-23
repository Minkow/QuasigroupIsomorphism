import Supplement.Simultaneous

/-!
# The order of an abelian projective section

Choose one matrix lift for each element. Their weights for conjugation
are distinct because the center of the full preimage is scalar.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Diagonal
universe v
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} (A : Frame P K)

def moveLinear {x : P} (hx : x ∈ A.H) : End K (End K V) where
  toFun := A.move x
  map_add' := map_add _
  map_smul' c L := by
    apply LinearMap.ext
    intro v
    exact A.linear hx c (L (x.val.symm v))

theorem eigen {x y : P} (hx : x ∈ A.H) (hy : y ∈ A.H) (c : K)
    (e : ∀ v, y.val (x.val v) = c • x.val (y.val v)) :
    A.moveLinear (A.H.inv_mem hx) (A.matrix y hy) = c • A.matrix y hy := by
  apply LinearMap.ext
  intro v
  change x.val.symm (y.val (x.val v)) = c • y.val v
  apply x.val.injective
  rw [x.val.apply_symm_apply,A.linear hx,e]

namespace Projection
variable {A} {f : P →* F} (B : Projection A f) {S : Subgroup F}
include B

theorem abelian_width [Finite V] [Finite F] [Nontrivial V] (n : S.Normal)
    (sub : S.comap f ≤ A.H) (ab : ¬Nonabelian S) : Nat.card S ≤ A.width (S.comap f) := by
  letI : FiniteDimensional K (A.space (S.comap f)) := Module.Finite.of_finite
  letI := Fintype.ofFinite S
  choose u hu using B.surj S
  have e (s : S) : f (u s).val = s.val := congrArg Subtype.val (hu s)
  have cent (s : S) : ∀ t ∈ S, f (u s).val * t = t * f (u s).val := by
    intro t ht
    rw [e]
    exact congrArg Subtype.val
      (show s * (⟨t,ht⟩ : S) = (⟨t,ht⟩ : S) * s from
        by_contra fun h => ab ⟨s,⟨t,ht⟩,h⟩)
  choose χ hχ using fun s => B.character sub (sub (u s).property) (cent s)
  have inj : Function.Injective χ := by
    intro a b h
    have m := (S.comap f).mul_mem ((S.comap f).inv_mem (u b).property) (u a).property
    have z := A.center_le_Z (n.comap f) sub m (fun x hx =>
      same_ratio (hχ a ⟨x,hx⟩) (h.symm ▸ hχ b ⟨x,hx⟩))
    rw [←B.kernel,MonoidHom.mem_ker,map_mul,map_inv,e,e,inv_mul_eq_one] at z
    exact Subtype.ext z.symm
  let v (s : S) : A.space (S.comap f) := ⟨_,A.belongs (sub (u s).property) (u s).property⟩
  have li : LinearIndependent K v := by
    apply LinearIndependent.of_comp (A.space (S.comap f)).val.toLinearMap
    apply simultaneous
    · intro i h
      obtain ⟨w,hw⟩ := exists_ne (0 : V)
      exact ((u i).val.val.map_ne_zero_iff.mpr hw) (DFunLike.congr_fun h w)
    intro i j d
    obtain ⟨s,hs⟩ : ∃ s, χ i s ≠ χ j s := by
      by_contra! h
      exact d (inj (MonoidHom.ext h))
    obtain ⟨x,rfl⟩ := B.surj S s
    refine ⟨A.moveLinear (A.H.inv_mem (sub x.property)),fun t => χ t (f.subgroupComap S x),
      fun t => ?_,hs⟩
    exact A.eigen (sub x.property) (sub (u t).property) _ (hχ t x)
  rw [Nat.card_eq_fintype_card]
  exact li.fintype_card_le_finrank

end Projection
end QIso.Supplement.Matrix.Frame
