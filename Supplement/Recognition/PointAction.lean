import Supplement.Recognition.Points

/-!
# Descending a set of points through a central projection
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Subgroup
universe u v

structure Cover {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (T : Subgroup (V ≃ₗ[K] V)) (G : Type u) [Group G] where
  π : T →* G
  onto : Function.Surjective π
  scalar : ∀ g : T, π g = 1 → ∃ c : K, ∀ x, g.val x = c • x

variable {G : Type u} {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Group G]
  {T : Subgroup (V ≃ₗ[K] V)} {P : V → Prop}

def Admits (T : Subgroup (V ≃ₗ[K] V)) (P : V → Prop) : Prop :=
  ∀ g : T, ∀ x, P x → P (g.val x)

namespace Admits
variable (h : Admits T P)

def send (g : T) (X : Point K P) : Point K P :=
  Point.ofVec K (g.val.map_ne_zero_iff.mpr X.nz) (h g _ X.good)

theorem image (g : T) (X : Point K P) : g.val X.vec ∈ (h.send g X).line :=
  mem_span_singleton_self _

theorem carries (g : T) (X : Point K P) {x : V} (m : x ∈ X.line) :
    g.val x ∈ (h.send g X).line := by
  obtain ⟨a,rfl⟩ := X.coord m
  rw [map_smul]
  exact (h.send g X).line.smul_mem a (h.image g X)

theorem send_one (X : Point K P) : h.send 1 X = X :=
  (h.send 1 X).same X X.nz (h.image 1 X) X.mem

theorem send_mul (g k : T) (X : Point K P) : h.send (g*k) X = h.send g (h.send k X) :=
  (h.send (g*k) X).same _ ((g*k).val.map_ne_zero_iff.mpr X.nz) (h.image _ _)
    (h.carries _ _ (h.image k X))

def action : T →* Equiv.Perm (Point K P) where
  toFun g := {
    toFun := h.send g
    invFun := h.send g⁻¹
    left_inv X := by rw [←h.send_mul,inv_mul_cancel,h.send_one]
    right_inv X := by rw [←h.send_mul,mul_inv_cancel,h.send_one] }
  map_one' := Equiv.ext h.send_one
  map_mul' g k := Equiv.ext (h.send_mul g k)

end Admits

namespace Cover
variable (C : Cover T G) (h : Admits T P)

theorem central : C.π.ker ≤ center T := by
  intro g m
  obtain ⟨c,k⟩ := C.scalar g (MonoidHom.mem_ker.mp m)
  apply mem_center_iff.mpr
  intro f
  refine Subtype.ext (LinearEquiv.ext fun x => ?_)
  change f.val (g.val x) = g.val (f.val x)
  rw [k,k,map_smul]

theorem descends : C.π.ker ≤ h.action.ker := by
  intro g m
  obtain ⟨c,k⟩ := C.scalar g (MonoidHom.mem_ker.mp m)
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro X
  apply (h.send g X).same X (g.val.map_ne_zero_iff.mpr X.nz) (h.image g X)
  rw [k]
  exact X.line.smul_mem c X.mem

def act : G →* Equiv.Perm (Point K P) :=
  C.π.liftOfSurjective C.onto ⟨h.action,C.descends h⟩

theorem act_eq (g : T) (X : Point K P) : C.act h (C.π g) X = h.send g X := by
  unfold act
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  rfl

theorem act_mem (g : T) {X : Point K P} {x : V} (m : x ∈ X.line) :
    g.val x ∈ (C.act h (C.π g) X).line := by rw [C.act_eq]; exact h.carries g X m

theorem hit (g : T) {X Y : Point K P} {x : V} (n : x ≠ 0)
    (m : x ∈ X.line) (t : g.val x ∈ Y.line) : C.act h (C.π g) X = Y :=
  (C.act h (C.π g) X).same Y (g.val.map_ne_zero_iff.mpr n) (C.act_mem h g m) t

theorem fixed_iff (g : T) (X : Point K P) :
    C.π g ∈ stab (C.act h) X ↔ g.val X.vec ∈ X.line := by
  change C.act h (C.π g) X = X ↔ _
  exact ⟨fun e => by have t := C.act_mem h g X.mem; rw [e] at t; exact t,fun m => C.hit h g X.nz X.mem m⟩

theorem fixed_of_preserves {A : Subgroup G} {X : Point K P}
    (s : Preserves (A.comap C.π) X.line) : A ≤ stab (C.act h) X := by
  intro a m
  obtain ⟨g,rfl⟩ := C.onto a
  exact (C.fixed_iff h _ _).mpr (s _ m _ X.mem)

end Cover
end QIso.Supplement.Recognition
