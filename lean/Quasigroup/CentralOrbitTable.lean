import Quasigroup.CentralOrbitBudget
import Quasigroup.TableProductJoin

/-! A panel on the quotient and commuting lifts of its markers now give a full detector table on the correct retained subgroup of the cover. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralOrbit
open Moving Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W]
    {π : G →* W} {x y s t : G} {H P : Subgroup W}
    {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 770000

variable (z : Central π.ker) (sur : Function.Surjective π)

variable [Finite G] {k m : ℕ} {J : Type v} (b : Panel p H J k)
    {r : Fin 3 → J → G} (a : ∀ i j, π (r i j) = b.a i j)
    (different : ∀ i l, i < l → ∀ j t, r i t*r l j = r l j*r i t)

include z sur a different in
def table [Finite W] (pos : 0 < m) (cap : k ≤ p^m) :
    Detector.Table p m (upper π H) J where
  U := b.lifted π r
  signs := r
  mark := marked z sur b a
  covers := b.spans_up z sur a
  comm := b.apart_up z a different
  size i j := (budget z sur b a i j).trans cap
  pos := pos

end QIso.CentralOrbit

