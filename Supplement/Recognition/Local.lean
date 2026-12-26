import Quasigroup.CentralSylow

/-!
# Subgroups normalizing a p-group of order greater than two

The order cutoff rules out a lone symmetry of an orthogonal space in
characteristic two. The normalizing subgroup need not contain the p-group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Subgroup
universe u v
variable {G : Type u} {T : Type v} [Group G] [Group T] {p : ℕ}

def Normalizes (A N : Subgroup G) : Prop :=
  ∀ g ∈ A, ∀ x ∈ N, g*x*g⁻¹ ∈ N

def Local (p : ℕ) (A : Subgroup G) : Prop :=
  ∃ N : Subgroup G, IsPGroup p N ∧ 2 < Nat.card N ∧ Normalizes A N

theorem Normalizes.mem {A N : Subgroup G} (h : Normalizes A N) {a : G} (m : a ∈ A) :
    a ∈ N.normalizer := by
  apply mem_normalizer_iff.mpr
  intro x
  refine ⟨h a m x,fun k => ?_⟩
  simpa only [inv_inv,←mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using
    h a⁻¹ (A.inv_mem m) _ k

theorem Normalizes.comap {A N : Subgroup G} (h : Normalizes A N) (π : T →* G) :
    Normalizes (A.comap π) (N.comap π) := by
  intro g m x n
  rw [mem_comap,map_mul,map_mul,map_inv]
  exact h _ m _ n

theorem Normalizes.characteristic {A N : Subgroup G} (h : Normalizes A N)
    (P : Subgroup N) (c : P.Characteristic) : Normalizes A (P.map N.subtype) := by
  intro g m x n
  obtain ⟨y,hy,rfl⟩ := n
  let f := N.normalizerMonoidHom ⟨g,h.mem m⟩
  exact ⟨f y,characteristic_iff_le_comap.mp c f hy,rfl⟩

variable {A : Subgroup G} (π : T →* G) (onto : Function.Surjective π)

/-- A Sylow subgroup of a central extension of a p-group surjects and
is characteristic. We need the target in an independent universe. -/
theorem covers [Fact p.Prime] [Finite T] {H : Subgroup T} (pg : IsPGroup p (H.map π))
    (S : Sylow p H) (central : π.ker ≤ center T) :
    (∀ x : H, ∃ y ∈ (S : Subgroup H), π y.val = π x.val) ∧
    (S : Subgroup H).Characteristic := by
  have surj := π.subgroupMap_surjective H
  have e := (S.mapSurjective surj).is_maximal' (pg.to_subgroup ⊤) le_top
  rw [Sylow.coe_mapSurjective] at e
  have rep (x : H) : ∃ y ∈ (S : Subgroup H), π y.val = π x.val := by
    obtain ⟨y,m,t⟩ := (show π.subgroupMap H x ∈
      (S : Subgroup H).map (π.subgroupMap H) by rw [←e]; trivial)
    exact ⟨y,m,congrArg (fun v : H.map π => v.val) t⟩
  refine ⟨rep,S.characteristic_of_normal ?_⟩
  constructor
  intro x m g
  obtain ⟨y,n,t⟩ := rep g
  have z : y.val⁻¹ * g.val ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,t,inv_mul_cancel]
  have k := mem_center_iff.mp (central z) x.val
  have eq : g*x*g⁻¹ = y*x*y⁻¹ := by
    apply Subtype.ext
    have w := congrArg (fun a => y.val * a * g.val⁻¹) k.symm
    change g.val*x.val*g.val⁻¹ = y.val*x.val*y.val⁻¹
    dsimp only at w
    group at w
    simpa only [zpow_neg_one] using w
  rw [eq]
  exact (S : Subgroup H).mul_mem ((S : Subgroup H).mul_mem n m) ((S : Subgroup H).inv_mem n)

include onto in
theorem Local.lift [Fact p.Prime] [Finite T] (central : π.ker ≤ center T) (a : Local p A) :
    Local p (A.comap π) := by
  obtain ⟨N,q,b,m⟩ := a
  let H := N.comap π
  let S := Classical.arbitrary (Sylow p H)
  have eq : H.map π = N := map_comap_eq_self_of_surjective onto N
  have pg : IsPGroup p (H.map π) := eq.symm ▸ q
  obtain ⟨rep,c⟩ := covers π pg S central
  refine ⟨_,S.isPGroup'.map H.subtype,?_,(m.comap π).characteristic _ c⟩
  have e : ((S : Subgroup H).map H.subtype).map π = H.map π := by
    refine le_antisymm (map_mono (map_subtype_le _)) ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,l,t⟩ := rep ⟨x,hx⟩
    exact ⟨_,⟨y,l,rfl⟩,t⟩
  rw [eq] at e
  apply b.trans_le
  rw [←e]
  exact Nat.card_le_card_of_surjective _ (π.subgroupMap_surjective _)

include onto in
theorem local_of_subgroup [Finite G] (N : Subgroup T)
    (pg : IsPGroup p N) (large : 2 < Nat.card N) (h : Normalizes (A.comap π) N)
    (free : ∀ x ∈ N, π x = 1 → x = 1) : Local p A := by
  refine ⟨N.map π,pg.map π,?_,?_⟩
  · have inj : Function.Injective (π.subgroupMap N) := by
      apply (injective_iff_map_eq_one _).mpr
      intro x e
      exact Subtype.ext (free _ x.property (congrArg Subtype.val e))
    exact large.trans_le (Nat.card_le_card_of_injective _ inj)
  intro g m
  obtain ⟨g,rfl⟩ := onto g
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h g m x hx,by rw [map_mul,map_mul,map_inv]⟩

end QIso.Supplement.Recognition
