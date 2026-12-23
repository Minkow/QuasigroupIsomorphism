import Quasigroup.TwinCore
import Quasigroup.TwinTransportSlot
import Quasigroup.TraceCharacters

/-! Faithful equivalent actions on the joint derived group determine a lift and its intertwining identities. No algorithm uses the equivalence chosen in this proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving Signed Parabolic Parabolic.Side Detection Tensor
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {p : ℕ} [Fact p.Prime] {m n L k : ℕ}
  {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  {Y : Type j} [AddCommGroup Y] [Module (ZMod p) Y]

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000

open BlockTest
variable {J : Type i} [Group J] {T : Pair G A B}
namespace Pair.Core
variable (C : T.Core J) (ρ : A →* AddAut X) (σ : B →* AddAut Y)
  (left : Function.Injective ρ) (right : Function.Injective σ) (e : X ≃+ Y)
  (law : ∀ (g : J) x, e (ρ (C.X g) x) = σ (C.Y g) (e x))

omit [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y] in
include law left right in
theorem action_eq (g h : J) : C.X g = C.X h ↔ C.Y g = C.Y h := by
  constructor
  · intro m
    apply right
    apply AddEquiv.ext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [←law,←law,m]
  intro m
  apply left
  apply AddEquiv.ext
  intro x
  apply e.injective
  rw [law,law,m]

omit [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y] in
include law left right in
theorem descent (a : Quasi A) (b : Quasi B) (n : ¬ T.Full) :
    ∃ u : A ≃* B, Pair.Lifts (T.graph a b n) u ∧ ∀ g x, e (ρ g x) = σ (u g) (e x) := by
  have eq := C.action_eq ρ σ left right e law
  let v := MulEquiv.ofBijective C.X ⟨fun g h d => C.inj (T.ext d ((eq g h).mp d)),C.left⟩
  let w := MulEquiv.ofBijective C.Y ⟨fun g h d => C.inj (T.ext ((eq g h).mpr d) d),C.right⟩
  let u := v.symm.trans w
  have t (g : J) : u (C.X g) = C.Y g := by
    change w (v.symm (v g)) = w g
    rw [v.symm_apply_apply]
  refine ⟨u,C.lifts_of a b n t,?_⟩
  intro g x
  obtain ⟨l,rfl⟩ := C.left g
  rw [show u ((T.x.comp C.inc) l) = _ from t l]
  exact law l x

end Pair.Core

theorem dual_injective (p : ℕ) [Fact p.Prime] [Module (ZMod p) X]
    (ρ : A →* AddAut X) (faith : Function.Injective ρ) :
    Function.Injective (dualAction p ρ) := by
  intro g h d
  apply inv_injective
  apply faith
  apply AddEquiv.ext
  intro x
  by_contra n
  obtain ⟨f,t⟩ := SmallIndex.prescribed _ (sub_ne_zero.mpr n) (1 : ZMod p)
  have m : f (ρ g⁻¹ x) = f (ρ h⁻¹ x) :=
    DFunLike.congr_fun (DFunLike.congr_fun d f.toAddMonoidHom) x
  rw [map_sub,m,sub_self] at t
  exact zero_ne_one t

end QIso.Twins
