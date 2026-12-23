import Quasigroup.DoublingEmbed

/-! Keeping ordered evaluation rules out exchanges and shears. Its stabilizer is precisely the contragredient diagonal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Doubling
open Module Congruence Glue Finset
universe u v w
variable {p : ℕ} [Fact p.Prime] {X : Type u} [AddCommGroup X] [Module (ZMod p) X]

variable [Finite X] (g : (End (ZMod p) (D p X))ˣ)
  (h : ∀ z w, E p X z w = E p X (g.val z) (g.val w))

def corner : X →+ X :=
  AddMonoidHom.mk' (fun x => (g.val (x,0)).1) (fun x y => by
    dsimp only
    rw [show ((x+y,0) : D p X) = (x,0)+(y,0) from Prod.ext rfl (zero_add _).symm, map_add]
    rfl)

include h

theorem no_shear (z : D p X) : corner g z.1 = (g.val z).1 := by
  apply separates (p := p)
  intro f
  obtain ⟨w,hw⟩ := (Ranks.equiv g).surjective (0,f)
  change g.val w = (0,f) at hw
  have e := (h (z.1,0) w).symm.trans (h z w)
  rw [hw] at e
  exact e

theorem onto : Function.Surjective (corner g) := by
  intro x
  obtain ⟨z,hz⟩ := (Ranks.equiv g).surjective (x,0)
  exact ⟨z.1,(no_shear g h z).trans (congrArg Prod.fst hz)⟩

theorem diagonal : g ∈ (embed p (X := X)).range := by
  let a := AddEquiv.ofBijective (corner g)
    ⟨Finite.injective_iff_surjective.mpr (onto g h),onto g h⟩
  refine ⟨a,Units.ext (LinearMap.ext fun z => Prod.ext (no_shear g h z) ?_)⟩
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := a.surjective y
  rw [second]
  change z.2 x = (g.val z).2 (corner g x)
  rw [show corner g x = (g.val (x,0)).1 from rfl]
  exact h (x,0) z

end QIso.Doubling

