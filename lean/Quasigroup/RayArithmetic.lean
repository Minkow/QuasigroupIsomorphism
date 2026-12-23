import Quasigroup.RayPatch

/-! Lift a projective marker to a vector using a chosen reference
vector. Changing both labels is an inverse operation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective
open Geometry Geometry.Rank Finset
universe u
variable {K : Type} [DivisionRing K] {V : Type} [AddCommGroup V] [Module K V]

theorem Plane.scale {x y z : V} (q : Plane K x y z)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (c : K) : Plane K (a • x) (b • y) (c • z) := by
  obtain ⟨u,v,rfl⟩ := q
  exact ⟨c*u*a⁻¹,c*v*b⁻¹,by
    rw [mul_smul,inv_smul_smul₀ ha,mul_smul (c*v),inv_smul_smul₀ hb,
      mul_smul,mul_smul,smul_add]⟩

namespace Patch.Ray
variable {X : Type u} [DecidableEq X] {B : Frame X} {F : Patch B}
    {a b c : X} {x y z t : F.V}

theorem plane (hx : F.Ray a x) (hy : F.Ray b y) (hz : F.Ray c z) :
    B.N.Has {a,b} c ↔ Plane F.K x y z := by
  obtain ⟨u,hu,rfl⟩ := hx.factor
  obtain ⟨v,hv,rfl⟩ := hy.factor
  obtain ⟨w,hw,rfl⟩ := hz.factor
  rw [F.on_two hx.mem hy.mem hz.mem]
  refine ⟨fun p => p.scale hu hv _,fun p => ?_⟩
  simpa only [inv_smul_smul₀ hu,inv_smul_smul₀ hv,inv_smul_smul₀ hw] using
    p.scale (inv_ne_zero hu) (inv_ne_zero hv) w⁻¹

theorem triple (hx : F.Ray a x) (hy : F.Ray b y) (hz : F.Ray c z)
    (ne : a ≠ b) (fresh : ¬B.N.Has {a,b} c) : FreeThree F.K x y z :=
  ⟨hx.independent hy ne,mt (hx.plane hy hz).mpr fresh⟩

theorem sum_line (hx : F.Ray a x) (hy : F.Ray b y) (hz : F.Ray c (x+y)) :
    B.N.Has {a,b} c := (hx.plane hy hz).mpr ⟨1,1,by simp⟩

theorem sum_mark (hx : F.Ray a x) (hy : F.Ray b y) (hz : F.Ray c (x+y)) (ne : a ≠ b) :
    B.N.Interior ∅ a b c := by
  refine ⟨hx.sum_line hy hz,?_,?_⟩
  · intro e
    have h := B.simple _ _ e
    subst c
    obtain ⟨k,eq⟩ := hx.proportional hz
    exact (hx.independent hy ne).second
      ⟨k-1,by rw [sub_smul,one_smul,eq,add_sub_cancel_left]⟩
  intro e
  have h := B.simple _ _ e
  subst c
  obtain ⟨k,eq⟩ := hy.proportional hz
  exact (hy.independent hx ne.symm).second
    ⟨k-1,by rw [sub_smul,one_smul,eq,add_sub_cancel_right]⟩

theorem mark_exists (hx : F.Ray a x) (hb : b ∈ F.area)
    (inside : B.N.Interior ∅ a b c) :
    ∃ y : F.V, F.Ray b y ∧ F.Ray c (x+y) := by
  have hc := F.closed (insert_subset hx.mem (singleton_subset_iff.mpr hb)) inside.on
  have hy := F.given hb
  have hz := F.given hc
  obtain ⟨u,v,eq⟩ := (hx.plane hy hz).mp inside.on
  have hu : u ≠ 0 := by
    intro e
    rw [e,zero_smul,zero_add] at eq
    exact inside.second ((F.on_one hb hc).mpr ⟨_,eq⟩)
  have hv : v ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at eq
    obtain ⟨w,hw⟩ := hx.along
    exact inside.first ((F.on_one hx.mem hc).mpr ⟨u*w,by rw [mul_smul,hw,eq]⟩)
  refine ⟨u⁻¹ • (v • F.f b),(hy.scale hv).scale (inv_ne_zero hu),?_⟩
  have z := hz.scale (inv_ne_zero hu)
  have step := congrArg (fun w => u⁻¹ • w) eq
  dsimp only at step
  rw [smul_add,inv_smul_smul₀ hu] at step
  rw [step]
  exact z

theorem mark_unique (hx : F.Ray a x) (ne : a ≠ b)
    (hy : F.Ray b y) (hy' : F.Ray b z)
    (ht : F.Ray c (x+y)) (ht' : F.Ray c (x+z)) : y = z := by
  obtain ⟨k,eq⟩ := hy.proportional hy'
  obtain ⟨l,q⟩ := ht.proportional ht'
  rw [smul_add,← eq] at q
  have e := (hx.independent hy ne).coeffs (a := l) (b := l) (c := 1) (d := k)
    (by rwa [one_smul])
  rwa [← e.2,e.1,one_smul] at eq

end Patch.Ray
end QIso.Projective
