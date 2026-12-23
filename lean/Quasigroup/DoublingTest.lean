import Quasigroup.DoublingEmbed

/-! An intertwining equation costs one evaluation form. A cyclic polar equation over the prime field costs one form on the primal summand. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Doubling
open Module Congruence Glue Finset
universe u v w
variable {p : ℕ} [Fact p.Prime] {X : Type u} [AddCommGroup X] [Module (ZMod p) X]

inductive Test (p : ℕ) (X : Type u) [AddCommGroup X] where
  | linear (L M : X →+ X)
  | form (B C : X →+ X →+ ZMod p)

namespace Test

def valid (a : AddAut X) : Test p X → Prop
  | .linear L M => ∀ x, a (L x) = M (a x)
  | .form B C => ∀ x y, B x y = C (a x) (a y)

def source : Test p X → Form p X
  | .linear L _ => Doubling.linear p L
  | .form B _ => primal B

def target : Test p X → Form p X
  | .linear _ M => Doubling.linear p M
  | .form _ C => primal C

theorem compare [Finite X] (a : AddAut X) (t : Test p X) :
    (∀ z w, t.source z w = t.target ((embed p a).val z) ((embed p a).val w)) ↔ valid a t := by
  cases t with
  | linear L M =>
    change (∀ z w : D p X, w.2 (L z.1) = ((embed p a).val w).2 (M (a z.1))) ↔ ∀ x, _
    constructor
    · intro h x
      apply separates (p := p)
      intro f
      obtain ⟨w,hw⟩ := (Ranks.equiv (embed p a)).surjective (0,f)
      have e := (second a w (L x)).trans (h (x,0) w)
      change (embed p a).val w = (0,f) at hw
      rw [hw] at e
      exact e
    intro h z w
    rw [← h,second]
  | form B C => exact ⟨fun h x y => h (x,0) (y,0),fun h z w => h z.1 w.1⟩

end Test

end QIso.Doubling

