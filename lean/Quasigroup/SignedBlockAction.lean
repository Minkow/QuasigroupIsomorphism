import Quasigroup.SignedStack

/-! Each protected block is recovered from an ambient matrix and its
inverse. Orthogonality forces invariance of the second block as well. -/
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
abbrev Stacked (D : Static k X δ) (E : Static k Y ε) := ↥(stack D E).group
namespace Stacked
variable (g : Stacked D E)

def run (z : X × Y) := g.val.val z

theorem left (x y : X × Y) :
    D.J.form (g.run x).1 (g.run y).1 = D.J.form x.1 y.1 :=
  (g.property.1.2 none x y).symm

theorem right (x y : X × Y) :
    E.J.form (g.run x).2 (g.run y).2 = E.J.form x.2 y.2 := by
  have e : D.J.form (g.run x).1 (g.run y).1 + E.J.form (g.run x).2 (g.run y).2 =
      D.J.form x.1 y.1 + E.J.form x.2 y.2 := g.property.1.1 x y
  rw [g.left] at e
  exact add_left_cancel e

theorem onto : Function.Surjective g.run := fun z => ⟨(g⁻¹).run z,Frame.back _ z⟩

def first : End k X :=
  (LinearMap.fst k X Y).comp (g.val.val.comp (LinearMap.inl k X Y))

def second : End k Y :=
  (LinearMap.snd k X Y).comp (g.val.val.comp (LinearMap.inr k X Y))

theorem split (v : X × Y) : g.run v = (g.first v.1,g.second v.2) := by
  apply Prod.ext
  · apply pairing_ext D.J
    intro x
    obtain ⟨z,e⟩ := g.onto (x,0)
    rw [←show (g.run z).1 = x from congrArg Prod.fst e,g.left]
    exact (g.left (v.1,0) z).symm
  apply pairing_ext E.J
  intro y
  obtain ⟨z,e⟩ := g.onto (0,y)
  rw [←show (g.run z).2 = y from congrArg Prod.snd e,g.right]
  exact (g.right (0,v.2) z).symm

theorem back (v : X × Y) :
    (g.first ((g⁻¹).first v.1),g.second ((g⁻¹).second v.2)) = v := by
  have t : g.run ((g⁻¹).run v) = v := Frame.back _ _
  rw [g.split,(g⁻¹).split] at t
  exact t

def fstUnit : (End k X)ˣ where
  val := g.first
  inv := (g⁻¹).first
  val_inv := LinearMap.ext fun x => congrArg Prod.fst (g.back (x,0))
  inv_val := LinearMap.ext fun x => by
    have t := (g⁻¹).back (x,0)
    rw [inv_inv] at t
    exact congrArg Prod.fst t

def sndUnit : (End k Y)ˣ where
  val := g.second
  inv := (g⁻¹).second
  val_inv := LinearMap.ext fun y => congrArg Prod.snd (g.back (0,y))
  inv_val := LinearMap.ext fun y => by
    have t := (g⁻¹).back (0,y)
    rw [inv_inv] at t
    exact congrArg Prod.snd t

end Stacked

end QIso.Signed
