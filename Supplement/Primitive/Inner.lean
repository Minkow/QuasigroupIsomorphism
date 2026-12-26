import Supplement.Primitive.Stabilizer

/-!
# Almost simple groups inside the automorphism group

The inner group meets every nontrivial normal subgroup. We record
the coset action of a maximal subgroup missing it without assuming
that a particular action of the simple group extends.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}

def ContainsInner (J : Subgroup (MulAut T)) : Prop := ∀ a : T, MulAut.conj a ∈ J

variable {J : Subgroup (MulAut T)} (h : ContainsInner J)

def inside (h : ContainsInner J) : T →* J := (MulAut.conj : T →* MulAut T).codRestrict J h

theorem twist_inner (e : J) (t : T) :
    e * inside h t * e⁻¹ = inside h (e.val t) := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro a
  change e.val (t*(e.val⁻¹ a)*t⁻¹) = e.val t * a * (e.val t)⁻¹
  rw [map_mul,map_mul,map_inv,MulAut.apply_inv_self]

theorem inside_normal : (inside h).range.Normal := by
  constructor
  rintro _ ⟨a,rfl⟩ e
  exact ⟨_,(twist_inner h e a).symm⟩

variable [IsSimpleGroup T]

theorem inside_injective (na : Nonabelian T) : Function.Injective (inside h) :=
  fun _ _ e => Diagonal.unique_inner na fun x =>
    DFunLike.congr_fun (congrArg Subtype.val e) x

theorem essential (L : Subgroup J) (l : L.Normal) (p : L ≠ ⊥) :
    (inside h).range ≤ L := by
  have s : (L.comap (inside h)).Normal := l.comap _
  rcases s.eq_bot_or_eq_top with e|e
  · apply False.elim
    apply p
    apply bot_unique
    intro a u
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply MulEquiv.ext
    intro t
    have b : a.val t * t⁻¹ ∈ L.comap (inside h) := by
      rw [mem_comap,map_mul,map_inv,←twist_inner]
      exact (commutator_le_inf L ⊤ (commutator_mem_commutator u (mem_top (inside h t)))).1
    rwa [e,mem_bot,mul_inv_eq_one] at b
  rintro _ ⟨t,rfl⟩
  exact show t ∈ L.comap (inside h) by rw [e]; trivial

theorem coset_faithful {B : Subgroup J}
    (miss : ¬ (inside h).range ≤ B) :
    Function.Injective (MulAction.toPermHom J (J ⧸ B)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [←normalCore_eq_ker]
  exact by_contra fun t => miss ((essential h _ (inferInstance : B.normalCore.Normal) t).trans
    B.normalCore_le)

theorem coset_degree [Finite T] (na : Nonabelian T) {B : Subgroup J}
    (miss : ¬ (inside h).range ≤ B) : 5 ≤ B.index := by
  rw [B.index_eq_card]
  exact degree na ((MulAction.toPermHom J (J ⧸ B)).comp (inside h))
    ((coset_faithful h miss).comp (inside_injective h na))

omit [IsSimpleGroup T] in
theorem coset_primitive {B : Subgroup J} [Nontrivial (J ⧸ B)] (max : IsCoatom B) :
    MulAction.IsPreprimitive J (J ⧸ B) := by
  apply (MulAction.isCoatom_stabilizer_iff_preprimitive J (QuotientGroup.mk (1 : J))).mp
  rwa [MulAction.stabilizer_quotient]

end QIso.Supplement.Primitive
