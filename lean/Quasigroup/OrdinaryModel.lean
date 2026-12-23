import Quasigroup.OrdinaryForms

/-! A classical product maps onto the acting group. Its action on the
space of the ambient pairing has an explicit finite sum decomposition. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Ordinary
open Gluing Gluing.Patch Tensor Congruence Congruence.Pairing Module
attribute [local instance] Tensor.diagonal
universe u v w t r i s h d a b c l
variable {G : Type u} [Group G] {H : Type w} [Group H]
    {p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {ι : Type i} {σ : Type s} {δ : Type d}
    (J : Pairing (ZMod p) V)

variable (ρ : H →* (End (ZMod p) V)ˣ)

structure Model (ρ : H →* (End (ZMod p) V)ˣ) where
  I : Type u
  F : I → Type t
  [known : DecidableEq I]
  [finiteI : Finite I]
  [groups : ∀ i, Group (F i)]
  data : Family.{b,t,c,u} p F
  φ : (∀ i, F i) →* H
  onto : Function.Surjective φ
  [act : DistribMulAction (∀ i, F i) V]
  law : ∀ g : ∀ i, F i, ∀ v : V, g • v = (ρ (φ g)).val v
  T : Type r
  [list : Fintype T]
  A : T → Type h
  [groupsA : ∀ j, AddCommGroup (A j)]
  [spaces : ∀ j, Module (ZMod p) (A j)]
  [finite : ∀ j, Finite (A j)]
  [acts : ∀ j, DistribMulAction (∀ i, F i) (A j)]
  good : ∀ j, data.supported (A j)
  legs : ∀ j, Parabolic.Leg (∀ i, F i) V (A j)
  covers : ∀ x, (∑ j, (legs j).back ((legs j).out x)) = x

namespace Model
attribute [local instance] known finiteI groups list groupsA spaces finite acts
variable {ρ} (D : Model ρ)

theorem on_square : letI := D.act
    HOneZero (∀ a, D.F a) (V ⊗[ZMod p] V) := by
  letI := D.act
  exact square D.legs D.covers (fun i j => D.data.tensor (D.good i) (D.good j))

variable [FiniteDimensional (ZMod p) V] (B : Frame (ZMod p) V σ δ)
    (ambient : ∀ g, ρ g ∈ B.group)
include D ambient

theorem on_forms :
    letI := Frame.act ρ ι
    HOneZero H (Forms (ZMod p) V ι) := by
  letI := D.act
  refine forms_vanish B.J ?_ ρ D.φ D.law D.onto D.on_square
  intro g x y
  rw [D.law,D.law]
  exact (ambient (D.φ g)).1.1 x y

end Model

end QIso.Ordinary
