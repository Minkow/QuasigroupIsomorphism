import Quasigroup.DetectionCancellation
import Quasigroup.DetectionDifference
import Quasigroup.DetectionSpanning

/-! Lifting on generators suffices. The auxiliary elements s,t must be
fixed before the two spanning families are used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
attribute [local instance] Tensor.diagonal

local notation "XY" => (End X × End Y)
local notation "Wxy" => (X ⊗[ZMod p] Y)

variable (R : Section G (X ⊗[ZMod p] Y) M) (D : Slides A B (End X × End Y))
  (s t : G)


theorem pre_act (g : G) : Slides.Pre (cross p) (both X Y g) (acts Wxy g) :=
  fun a b => cross_pre a b g

def testPair : A →+ B →+ End Wxy :=
  D.formula (cross p) (both X Y s) (both X Y t)

def Lifts (S : Set A) (T : Set B) :=
  ∀ a ∈ S, ∀ b ∈ T, ∃ u v : G, D.Test a b (both X Y u) (both X Y v)
    (both X Y s) (both X Y t)

theorem passes {S : Set A} {T : Set B} (sa : AddSubgroup.closure S = ⊤)
    (sb : AddSubgroup.closure T = ⊤) (start : Pass R (cross p D.i D.j))
    (l : Lifts D s t S T) : ∀ a b, Pass R (testPair (p := p) D s t a b) := by
  refine extend_pair sa sb ?_
  intro a ha b hb
  obtain ⟨u,v,test⟩ := l a ha b hb
  unfold testPair
  rw [← D.cancel (cross p) test (pre_act u) (pre_act v) (pre_act s) (pre_act t)]
  exact ((start.mul (Pass.diff R u)).mul (Pass.diff R v)).mul
    (((Pass.one R).add (Pass.action R s)).sub (Pass.action R t))

theorem Pass.pair {a b c d : G} (outer : win X Y a * win X Y b = 0)
    (inner : win X Y c * win X Y d = 0) (off : win X Y a * win X Y d = 0) :
    Pass R (cross p (win X Y a * win X Y c) (win X Y b * win X Y d)) := by
  have h := (Pass.double R outer).mul (Pass.double R inner)
  rwa [cross_mul,off,map_zero,AddMonoidHom.zero_apply,add_zero] at h


end QIso.Detection
