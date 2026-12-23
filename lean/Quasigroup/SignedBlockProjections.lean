import Quasigroup.SignedBlockAction

/-! The two units extracted from the joint stabilizer lie in their
respective frame groups. Equality there determines the joint matrix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Module Congruence Congruence.Pairing
universe u v w t l r m i j
variable {k : Type u} [Field k]
  {X : Type v} [AddCommGroup X] [Module k X]
  {Y : Type w} [AddCommGroup Y] [Module k Y]
  {δ : Type i} {ε : Type j}

variable {D : Static k X δ} {E : Static k Y ε}
namespace Stacked
variable (g : Stacked D E)

theorem fst_mem : g.fstUnit ∈ D.group := by
  refine ⟨⟨fun x y => g.left (x,0) (y,0),?_⟩,fun i => Fin.elim0 i⟩
  exact fun i x y => g.property.1.2 (some (.inl i)) (x,0) (y,0)

theorem snd_mem : g.sndUnit ∈ E.group := by
  refine ⟨⟨fun x y => g.right (0,x) (0,y),?_⟩,fun i => Fin.elim0 i⟩
  exact fun i x y => g.property.1.2 (some (.inr i)) (0,x) (0,y)

def firstHom (D : Static k X δ) (E : Static k Y ε) : Stacked D E →* (End k X)ˣ where
  toFun := fstUnit
  map_one' := Units.ext (LinearMap.ext fun _ => rfl)
  map_mul' a b := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    change (a.run (b.run (x,0))).1 = a.first (b.first x)
    rw [a.split,b.split]

def secondHom (D : Static k X δ) (E : Static k Y ε) : Stacked D E →* (End k Y)ˣ where
  toFun := sndUnit
  map_one' := Units.ext (LinearMap.ext fun _ => rfl)
  map_mul' a b := by
    apply Units.ext
    apply LinearMap.ext
    intro y
    change (a.run (b.run (0,y))).2 = a.second (b.second y)
    rw [a.split,b.split]

theorem components {a : (End k X)ˣ} {b : (End k Y)ˣ}
    (e : firstHom D E g = a) (t : secondHom D E g = b) (v : X × Y) :
    g.val.val v = (a.val v.1,b.val v.2) := by
  subst a b
  exact g.split v

end Stacked

end QIso.Signed
