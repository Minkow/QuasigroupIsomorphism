import Supplement.Realization.Cone

/-!
# Connecting a nonzero level of the pairing

For a fixed singular vector x, all singular vectors y with B(x,y)=1
are connected by steps between perpendicular vectors. The extra
intermediate direction handles x in the span of the two endpoints.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  {O : Model K V} {x y z : V}

def Level (O : Model K V) (x y : V) : Prop := Singular O y ∧ O.B x y = 1

theorem Level.apart (s : Singular O x) (h : Level O x y) : Apart K x y := by
  intro m
  obtain ⟨a,e⟩ := mem_span_singleton.mp m
  have t := h.2
  rw [←e,O.B.scale,s.1,mul_zero] at t
  exact zero_ne_one t

theorem Level.nonempty (s : Singular O x) (n : x ≠ 0) : ∃ v, Level O x v := by
  obtain ⟨u,e⟩ := O.unit n
  obtain ⟨c,t,h,k⟩ := O.adjust s.1 s.2 e
  let w := u+c•x
  have l : Singular O w := ⟨h,k⟩
  have r : O.B x w ≠ 0 := fun g => one_ne_zero (t.symm.trans (O.B.flip_zero g))
  exact ⟨_,l.scale (O.B x w)⁻¹,by rw [O.B.scale,inv_mul_cancel₀ r]⟩

variable [Finite K] [Finite V] (hi : 35 < finrank K V)
include hi

theorem level_aux {L U : Submodule K V} (d : finrank K L ≤ 14) (l : U ≤ L)
    (n : x ∉ U) (m : x ∈ L) :
    ∃ w, Level O x w ∧ w ∉ L ∧ w ∈ perp O.B U := by
  obtain ⟨f,u,e⟩ := functional n
  obtain ⟨v,a,b,q,t⟩ := realize O hi L d 0 f
  have s : Singular O v := ⟨b.trans (origin O).1,q.trans (origin O).2⟩
  have k : O.B x v ≠ 0 := fun h => one_ne_zero (((t x m).trans e).symm.trans (O.B.flip_zero h))
  refine ⟨_,⟨s.scale (O.B x v)⁻¹,by rw [O.B.scale,inv_mul_cancel₀ k]⟩,
    out_scale a (inv_ne_zero k),?_⟩
  exact (perp O.B U).smul_mem _ (show v ∈ perp O.B U from
    fun z h => (t z (l h)).trans (u z h))

theorem level_connected {A : Type u} (g : V → A)
    (step : ∀ y z, Level O x y → Level O x z → O.B y z = 0 → g y = g z)
    (s : Singular O x) (n : x ≠ 0) (a : Level O x y) (b : Level O x z) : g y = g z := by
  have link (i j : V) (r : Level O x i) (t : Level O x j) (d : x ∉ plane K i j) : g i = g j := by
    let L := plane K i j ⊔ K ∙ x
    have dx : finrank K L ≤ 14 := (grow _ _).trans (by have := plane_size K i j; omega)
    obtain ⟨w,h,_,k⟩ := level_aux (O := O) hi dx le_sup_left d
      (Submodule.mem_sup_right (mem_span_singleton_self _))
    exact (step _ _ r h (O.B.flip_zero (k _ (plane_L K _ _)))).trans
      (step _ _ h t (k _ (plane_R K _ _)))
  let L := plane K y z ⊔ K ∙ x
  have d : finrank K L ≤ 14 := (grow _ _).trans (by have := plane_size K y z; omega)
  have mx : x ∈ L := Submodule.mem_sup_right (mem_span_singleton_self _)
  obtain ⟨v,h,k,_⟩ := level_aux (O := O) hi d bot_le (by rwa [mem_bot]) mx
  have hy : v ∉ plane K x y := fun m => k (plane_le_of_both mx
    (Submodule.mem_sup_left (plane_L K _ _)) m)
  have hz : v ∉ plane K x z := fun m => k (plane_le_of_both mx
    (Submodule.mem_sup_left (plane_R K _ _)) m)
  exact (link y v a h (off_first hy (a.apart s) n)).trans
    (link z v b h (off_first hz (b.apart s) n)).symm

end QIso.Supplement.Realization
