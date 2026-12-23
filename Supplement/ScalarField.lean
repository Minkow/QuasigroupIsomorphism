import Supplement.NormalizedRing

/-!
# The semilinear action and its linear kernel

The field is a subring of the original additive endomorphism ring.
An automorphism of a finite field is determined by its value on one
multiplicative generator. The coarser bound by the field order suffices.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix
open Module Clifford Subgroup
universe v
variable {V : Type v} [AddCommGroup V] {P : Subgroup (AddAut V)}
  {A : Subring (Ops V)} {K : Type v} [Field K] [Module K V]

def Normalized.twist (h : Normalized P A) : P →* (A ≃+* A) where
  toFun g := {
    toFun c := ⟨_,h g _ c.property⟩
    invFun c := ⟨_,h g⁻¹ _ c.property⟩
    left_inv c := Subtype.ext ((transport g.val).symm_apply_apply c.val)
    right_inv c := Subtype.ext ((transport g.val).apply_symm_apply c.val)
    map_mul' a b := Subtype.ext (map_mul (transport g.val) a.val b.val)
    map_add' a b := Subtype.ext (map_add (transport g.val) a.val b.val) }
  map_one' := RingEquiv.ext fun _ => Subtype.ext (AddMonoidHom.ext fun _ => rfl)
  map_mul' _ _ := RingEquiv.ext fun _ => rfl

structure Frame (P : Subgroup (AddAut V)) (K : Type v) [Field K] [Module K V] where
  maximal : MaximalScalars P (Module.toAddMonoidEnd K V).range
  twist : P →* (K ≃+* K)
  semi : ∀ (g : P) (c : K) x, g.val (c • x) = twist g c • g.val x

theorem frame [Finite V] [Nontrivial V]
    (irr : (motion P.subtype ⊤).Irreducible) (prim : (motion P.subtype ⊤).Primitive) :
    ∃ (K : Type v) (_ : Field K) (_ : Finite K) (_ : Module K V), Nonempty (Frame P K) := by
  obtain ⟨B,b⟩ := maximal_ring P
  letI : Field B := b.field irr prim
  refine ⟨B,inferInstance,inferInstance,inferInstance,⟨⟨?_,b.norm.twist,?_⟩⟩⟩
  · change MaximalScalars P B.subtype.range
    rwa [B.range_subtype]
  intro g c x
  exact (transport_apply g.val c.val x).symm

namespace Frame
variable (A : Frame P K)

abbrev H : Subgroup P := A.twist.ker

theorem index [Finite K] : A.H.index ≤ Nat.card K := by
  rw [H,index_ker]
  obtain ⟨z,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  let f : A.twist.range → K := fun a => a.val z
  apply Nat.card_le_card_of_injective f
  intro a b e
  apply Subtype.ext
  apply RingEquiv.ext
  intro c
  by_cases t : c = 0
  · rw [t,map_zero,map_zero]
  obtain ⟨n,w⟩ := gen (Units.mk0 c t)
  have u : z.val^n = c := by
    simpa using congrArg Units.val w
  rw [←u,map_pow,map_pow,show a.val z = b.val z from e]

theorem linear {g : P} (h : g ∈ A.H) (c : K) (x : V) :
    g.val (c • x) = c • g.val x := by
  rw [A.semi,MonoidHom.mem_ker.mp h]
  rfl

def rep : A.H →* (V ≃ₗ[K] V) where
  toFun g := { g.val.val with map_smul' := A.linear g.property }
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

theorem rep_injective : Function.Injective A.rep :=
  fun _ _ h => Subtype.ext (Subtype.ext (AddEquiv.ext fun x => DFunLike.congr_fun h x))

end Frame
end QIso.Supplement.Matrix
