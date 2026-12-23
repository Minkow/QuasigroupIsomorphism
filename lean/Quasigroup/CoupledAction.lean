import Quasigroup.SiftProjection
import Quasigroup.SiftTransport

/-! A homomorphism into a product of commuting actions. Its
coordinates may be arbitrarily coupled. Orbit labels are chosen
points of the original explicit set. -/
set_option autoImplicit false
namespace QIso.Coupled
open Short Schreier Glue
universe u v w z r t
variable {G : Type u} [Group G] {F : Type v} [Group F] {C : Type w} [Group C]
  {Y : Type z} [MulAction G Y] [MulAction F Y] [MulAction C Y]
  {A : Type r}

structure Action (G : Type u) (F : Type v) (C : Type w) (Y : Type z)
    [Group G] [Group F] [Group C] [MulAction G Y] [MulAction F Y] [MulAction C Y] where
  left : G →* F
  right : G →* C
  effect : ∀ g : G, ∀ y : Y, g • y = left g • right g • y
  comm : ∀ f : F, ∀ c : C, ∀ y : Y, f • c • y = c • f • y

structure Data (G : Type u) (F : Type v) (C : Type w) (Y : Type z)
    [Group G] [Group F] [Group C] [MulAction G Y] [MulAction F Y] [MulAction C Y]
    extends Action G F C Y where
  pick : Y → Y
  within : ∀ y : Y, ∃ c : C, c • y = pick y
  fixed : ∀ (c : C) (y : Y), pick (c • y) = pick y

namespace Data
variable (d : Data G F C Y)

def Label := {y : Y // d.pick y = y}

instance [DecidableEq Y] : DecidableEq d.Label := inferInstanceAs (DecidableEq (Subtype _))
instance [Finite Y] : Finite d.Label := inferInstanceAs (Finite (Subtype _))

def root (x : d.Label) : Y := x.val

theorem root_inj : Function.Injective d.root := fun _ _ e => Subtype.ext e

theorem idem (y : Y) : d.pick (d.pick y) = d.pick y := by
  obtain ⟨c,e⟩ := d.within y
  exact (congrArg d.pick e.symm).trans (d.fixed c y)

def label (y : Y) : d.Label := ⟨d.pick y,d.idem y⟩

@[simp] theorem label_root (x : d.Label) : d.label (d.root x) = x :=
  Subtype.ext x.property

@[simp] theorem same (c : C) (y : Y) : d.label (c • y) = d.label y :=
  Subtype.ext (d.fixed c y)

theorem fiber (x : d.Label) (y : Y) :
    d.label y = x ↔ ∃ c : C, c • d.root x = y := by
  constructor
  · intro e
    obtain ⟨c,h⟩ := d.within y
    exact ⟨c⁻¹,by rw [←e]; change c⁻¹ • d.pick y = _; rw [←h,inv_smul_smul]⟩
  rintro ⟨c,rfl⟩
  rw [d.same,d.label_root]

theorem split_effect (g : G) (y : Y) :
    d.label (g • y) = d.label (d.left g • y) := by
  rw [d.effect,d.comm,d.same]

theorem via (g : G) (y : Y) :
    d.label (g • d.root (d.label y)) = d.label (g • y) := by
  obtain ⟨c,e⟩ := d.within y
  change d.label (g • d.pick y) = _
  rw [←e,d.split_effect,d.comm,d.same,d.split_effect]

instance : MulAction G d.Label where
  smul g x := d.label (g • d.root x)
  one_smul x := by change d.label ((1:G) • d.root x) = x; rw [one_smul,d.label_root]
  mul_smul a b x := by
    change d.label ((a*b) • d.root x) = d.label (a • d.root (d.label (b • d.root x)))
    rw [d.via,mul_smul]

theorem map_label (g : G) (y : Y) : d.label (g • y) = g • d.label y := (d.via g y).symm

end Data
end QIso.Coupled
