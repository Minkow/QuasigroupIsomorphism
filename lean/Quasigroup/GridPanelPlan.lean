import Quasigroup.GridPanelStraight
import Quasigroup.SliceLiftAssign
import Quasigroup.InnerLayerClassical
import Quasigroup.CutRouterRoots

/-! An aligned row consists of the same embedded test for the prime scan and every detector, together with its natural index and volume bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GridPanel
open Matrix Planes Planes.PlanarSL SliceLift Hyperbolic SignedPanel Parabolic
open Signed CentralOrbit Separation InnerLayer Extension
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {p m r a b k : ℕ} [Fact p.Prime] [CharP K p]
    {G : Type u} [Group G] {W : Type u} [Group W] {π : W →* G}
attribute [local instance] Test.field Test.char
set_option maxHeartbeats 1710000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 12100

def stripe (T : Test W p a b) (large : 256*(b+1)^3 < a) (t : Fin 3) :=
  (T.f.comp (pack T.K p (fit T large))).comp (place p (width a) t)

structure Plan (π : W →* G) (p a b k : ℕ) [Fact p.Prime] (large : 256*(b+1)^3 < a) where
  data : Test W p a b
  H : Subgroup G
  pf : Perfect H
  cost : H.index ≤ k^28
  dirs : Panel p H Side (k^4)
  used : ∀ i j, dirs.a i j ∈ (π.comp (stripe data large i)).range
  roots : CutRouter.Roots H k

def allow {H : Subgroup G} {l : ℕ} (A : Panel p H Side l) (c : l ≤ k) : Panel p H Side k where
  U := A.U
  a := A.a
  power := A.power
  stable := A.stable
  fixed := A.fixed
  normal := A.normal
  spans := A.spans
  apart := A.apart
  cost i j := (A.cost i j).trans c

omit [Field K] [DecidableEq I] in
theorem size [Finite K] (rank : Nat.card K ^ Fintype.card I ≤ k) :
    Nat.card (V I K) ≤ k^2 := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := I),pow_two]
  exact Nat.mul_le_mul rank rank

end QIso.GridPanel

