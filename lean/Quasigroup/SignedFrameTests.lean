import Quasigroup.SignedSymmetric

/-! Static forms encode the defining pairing, agreement of the two
actions, and the positive coordinate projector in linear type. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]


open Module Congruence Congruence.Pairing
variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Finite K]
  {ψ : K →+ ZMod p} {form : Bool}
  {X : Type r} [AddCommGroup X] [Module (ZMod p) X]

variable [CharP K p]

def coreFrame (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Module (ZMod p) K]
    [Finite K] [CharP K p] (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I]
    (form : Bool) : Congruence.Frame (ZMod p) (Block I K) (Fin 0) (Tags p K form) where
  J := symmetric s I (SmallIndex.coordinate p K).choose_spec
  fixed j := (fieldForm s I (scalar p K j.2)).comp (LinearMap.fst ..)
    ((lane I K j.1).toZModLinearMap p)
  pins := Fin.elim0

theorem protected_value (s : Shape K) (a : Lane form) (j : Letters p K)
    (x y : Block I K) :
    (coreFrame p s I form).fixed (a,j) x y =
      scalar p K j (s.form x.1 (lane I K a y)) := rfl

omit [Finite K] [CharP K p] in
theorem tag_count (form : Bool) :
    Fintype.card (Tags p K form) =
      (if form then 2 else 3) * finrank (ZMod p) K := by
  cases form <;> simp [Tags,Letters,Lane,Fintype.card_prod,Fintype.card_sum]

abbrev CoreGroup (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Module (ZMod p) K]
    [Finite K] [CharP K p] (s : Shape K) (I : Type v) [Fintype I] [DecidableEq I]
    (form : Bool) := ↥(coreFrame p s I form).group

namespace CoreGroup
variable (g : CoreGroup p s I form)

def run (z : Block I K) : Block I K := g.val.val z

theorem test (a : Lane form) (x y : Block I K) :
    s.form (g.run x).1 (lane I K a (g.run y)) = s.form x.1 (lane I K a y) :=
  scalar_ext (p := p) (fun j => (g.property.1.2 (a,j) x y).symm)

theorem onto : Function.Surjective g.run :=
  fun z => ⟨(g.val⁻¹).val z,Congruence.Frame.back _ _⟩

end CoreGroup

end QIso.Signed
