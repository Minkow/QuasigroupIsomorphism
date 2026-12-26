import Supplement.PolarPair.Orbit
import Supplement.ProjectiveLaw

/-!
# Passing to a simple central quotient

It suffices for every subgroup containing the proposed pair to
contain the conjugates of a single noncentral element. Simplicity
is used here only, after projection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

theorem simple_quotient {G : Type v} [Group G] {T : Subgroup G}
    [IsSimpleGroup (T ⧸ center T)] {a b : G} (ma : a ∈ T) (mb : b ∈ T)
    (r : T) (nz : r ∉ center T)
    (conjugates : ∀ H : Subgroup G, H ≤ T → a ∈ H → b ∈ H →
      ∀ c : T, c.val * r.val * c.val⁻¹ ∈ H) :
    ∃ x y : T ⧸ center T, Subgroup.closure {x,y} = ⊤ := by
  let π := QuotientGroup.mk' (center T)
  let x := π ⟨a,ma⟩
  let y := π ⟨b,mb⟩
  let L := Subgroup.closure ({x,y} : Set (T ⧸ center T))
  let N := L.comap π
  have m : r ∈ N.normalCore := by
    intro c
    apply (mem_map_iff_mem (f := T.subtype) Subtype.coe_injective).mp
    apply conjugates _ (map_subtype_le N) _ _ c
    · exact ⟨⟨a,ma⟩,show x ∈ L from subset_closure (by simp),rfl⟩
    exact ⟨⟨b,mb⟩,show y ∈ L from subset_closure (by simp),rfl⟩
  have n : (N.normalCore.map π).Normal :=
    (inferInstance : N.normalCore.Normal).map _ (QuotientGroup.mk'_surjective _)
  have t := n.eq_bot_or_eq_top.resolve_left (fun u => nz ((QuotientGroup.eq_one_iff r).mp
    (mem_bot.mp (u ▸ mem_map_of_mem π m))))
  exact ⟨x,y,top_unique (t.ge.trans ((map_mono N.normalCore_le).trans (map_comap_le π L)))⟩

theorem by_points [Finite V] [IsSimpleGroup (Projectivization (fullGroup O))]
    (mg : g ∈ Recognition.Derived O) (mh : h ∈ Recognition.Derived O)
    (p : O.B x z ≠ 0) (points : ∀ H : Subgroup (V ≃ₗ[K] V), H ≤ Recognition.Derived O →
      g ∈ H → h ∈ H → FullAt H O x ∧ FullAt H O z)
    (r : Recognition.Derived O) (nz : r ∉ center (Recognition.Derived O))
    (b : Short O y w r.val) (n : y ≠ 0) (s : Singular O y) (u : Singular O w)
    (v : O.B y w = 0) :
    ∃ a b : Projectivization (fullGroup O), Subgroup.closure {a,b} = ⊤ := by
  apply simple_quotient mg mh r nz
  intro H sub a l f
  obtain ⟨i,j⟩ := points H sub a l
  have m := inside O f.property
  exact (everywhere i j (sub.trans (inside O)) p
    (fun t => n (f.val.injective (t.trans (map_zero _).symm))) (s.image m)
    (u.image m) ((m.1 _ _).trans v)).mem (b.conj m)

end QIso.Supplement.PolarPair
