import Supplement.Primitive.Input

/-!
# Excluding an alternating product

The tested group contains a copy of T inside every nontrivial
normal subgroup. It suffices that its derived subgroup normalize
this one copy. This includes the case where a permutation swaps
two copies of T.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
variable {f : T →* G}

structure Section (f : T →* G) : Prop where
  faithful : Function.Injective f
  essential : ∀ L : Subgroup G, L.Normal → L ≠ ⊥ → f.range ≤ L
  stable : _root_.commutator G ≤ f.range.normalizer

theorem into_derived {U : Type v} [Group U] [IsSimpleGroup U] (na : Nonabelian U)
    (d : U →* G) (x : U) : d x ∈ _root_.commutator G := by
  have h : ⁅(⊤ : Subgroup U),⊤⁆ ≤ (_root_.commutator G).comap d := by
    refine commutator_le.mpr fun a _ b _ => ?_
    rw [mem_comap,map_commutatorElement]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  rw [perfect na] at h
  exact h (mem_top x)

namespace Section
variable (s : Section f) [IsSimpleGroup T]
include s

theorem product_large (D : ProductAction G n) (h : 5 ≤ D.m) : Factors.Alternating T D.m := by
  have hi : 5 ≤ Fintype.card (Fin D.m) := by rwa [Fintype.card_fin]
  letI := Factors.alt_simple hi
  have na := Factors.alt_nonab hi
  let i : Fin D.r := ⟨0,D.pos⟩
  let c : Alt D.m →* (Fin D.r → Alt D.m) := {
    toFun a _ := a
    map_one' := rfl
    map_mul' _ _ := rfl
  }
  have nz : D.power.range ≠ ⊥ := by
    obtain ⟨u,m⟩ := exists_ne (1 : Alt D.m)
    intro t
    have v : D.power (c u) ∈ D.power.range := ⟨_,rfl⟩
    rw [t,mem_bot] at v
    exact m (congrFun (D.embed (v.trans (map_one _).symm)) i)
  have l := s.essential _ D.normal nz
  let a := f.codRestrict D.power.range (fun x => l ⟨x,rfl⟩)
  let e := MonoidHom.ofInjective D.embed
  let q := e.symm.toMonoidHom.comp a
  have eq (x : T) : D.power (q x) = f x :=
    congrArg Subtype.val (e.apply_symm_apply (a x))
  obtain ⟨x,m⟩ := exists_ne (1 : T)
  have v : ∃ j, q x j ≠ 1 := by
    by_contra! k
    exact m (s.faithful (by rw [←eq,show q x = 1 from funext k,map_one,map_one]))
  obtain ⟨j,p⟩ := v
  let b := (Pi.evalMonoidHom (fun _ : Fin D.r => Alt D.m) j).comp q
  have n : b.range.Normal := by
    constructor
    rintro _ ⟨t,rfl⟩ u
    have y := s.stable (into_derived na (D.power.comp c) u)
    obtain ⟨z,v⟩ := (mem_normalizer_iff.mp y (f t)).mp ⟨t,rfl⟩
    have w : q z = c u * q t * (c u)⁻¹ := by
      apply D.embed
      rw [eq,map_mul,map_mul,map_inv,eq]
      exact v
    exact ⟨z,congrFun w j⟩
  have sur := MonoidHom.range_eq_top.mp (n.eq_bot_or_eq_top.resolve_left fun t =>
    p (Subgroup.mem_bot.mp (t ▸ (show b x ∈ b.range from ⟨_,rfl⟩))))
  have inj := (simple_dichotomy b).resolve_right (fun k => p (k x))
  exact ⟨h,⟨MulEquiv.ofBijective b ⟨inj,sur⟩⟩⟩

theorem product_small [Finite G] (na : Nonabelian T) (D : ProductAction G n) (h : D.m ≤ 4) :
    bits G ≤ budget n := by
  have z : Function.Injective D.topAction := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    by_contra k
    have v := s.essential D.topAction.ker inferInstance k
    let a := f.codRestrict D.topAction.ker (fun x => v ⟨x,rfl⟩)
    obtain ⟨t,l⟩ := exists_ne (1 : T)
    apply l
    apply s.faithful
    suffices a t = 1 by exact congrArg Subtype.val (this.trans (map_one a).symm)
    apply D.faithful
    funext i
    let b := (Pi.evalMonoidHom (fun _ : Fin D.r => Perm (Fin D.m)) i).comp (D.base.comp a)
    have m := (simple_dichotomy b).resolve_left fun inj => by
      have w := degree na b inj
      rw [Nat.card_fin] at w
      omega
    rw [map_one]
    exact m t
  have m := Nat.card_le_card_of_injective _ z
  rw [Nat.card_perm,Nat.card_fin] at m
  have p := floor_bits D.degree
  refine ((monotone Nat.card_pos m).trans (perm_cost D.r)).trans ?_
  unfold budget
  nlinarith [mul_self_le_mul_self (Nat.cast_nonneg D.r) p]

theorem price [Finite G] {X : Type u} [Finite X] [Nontrivial X] [MulAction G X]
    (old : Factors.PrimitiveSize.{u}) (na : Nonabelian T) (other : ∀ l, ¬ Factors.Alternating T l)
    (big : 25 ≤ Nat.card X) (prim : MulAction.IsPreprimitive G X)
    (k : Function.Injective (MulAction.toPermHom G X)) : bits G ≤ budget (Nat.card X) := by
  rcases old G X prim k with small|pair|b
  · omega
  · obtain ⟨D⟩ := pair
    by_cases h : 5 ≤ D.m
    · exact (other _ (s.product_large D h)).elim
    · exact s.product_small na D (by omega)
  · exact b

end Section

variable [IsSimpleGroup T] {J : Subgroup (MulAut T)} (h : ContainsInner J) (na : Nonabelian T)
include na in
theorem inner_section : Section (inside h) where
  faithful := inside_injective h na
  essential := essential h
  stable := by rw [normalizer_eq_top_iff.mpr (inside_normal h)]; exact le_top

include na h in
theorem trivial_center (e : J) (p : ∀ b, e * b * e⁻¹ = b) : e = 1 := by
  apply Subtype.ext
  apply MulEquiv.ext
  intro a
  exact inside_injective h na ((twist_inner h e a).symm.trans (p _))

end QIso.Supplement.Primitive
