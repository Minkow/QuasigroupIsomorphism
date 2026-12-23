import Quasigroup.MatrixSum
import Quasigroup.TensorFallback

/-! A degree zero or one word fits a single small orbit. A word of
degree two carries two small slots, without restrictions on their dependence. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n : ℕ}

open scoped TensorProduct
open Module
attribute [local instance] Tensor.diagonal
variable {p m k : ℕ} [Fact p.Prime]

def Embedded.small {b : ℕ} [Finite M] (h : Nat.card M ≤ b) : Embedded C M := by
  intro J _ _ x π _ Y _ _ _ R P w
  letI := DistribMulAction.compHom M π
  let y := P.program w (Section.oneLayer J (R.size.trans h))
  exact y.compute x.member x.test x.gens x.all

inductive Word (p m : ℕ) [Fact p.Prime] (C : Type w) [Group C]
    (M : Type v) [AddCommGroup M] [DistribMulAction C M]
  | short [Finite M] (size : Nat.card M ≤ p^m)
  | pair (A B : Type v) [AddCommGroup A] [AddCommGroup B]
      [Module (ZMod p) A] [Module (ZMod p) B]
      [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B]
      [DistribMulAction C A] [DistribMulAction C B]
      (left : finrank (ZMod p) A ≤ m) (right : finrank (ZMod p) B ≤ m)
      (sectionMap : Section C (A ⊗[ZMod p] B) M)

structure WordSum (p m : ℕ) [Fact p.Prime] (C : Type w) [Group C]
    (M : Type v) [AddCommGroup M] [DistribMulAction C M] where
  count : ℕ
  space : Fin count → Type v
  [add : ∀ i, AddCommGroup (space i)]
  [act : ∀ i, DistribMulAction C (space i)]
  word : ∀ i, Word p m C (space i)
  relation : Section C (∀ i, space i) M

attribute [instance] WordSum.add WordSum.act

variable (pick : Problem.Choose.{w,v,v} p m k) (finish : Problem.Terminal pick)

def Word.embedded (z : Word p m C M) : Embedded C M := by
  cases z with
  | short size => exact Embedded.small size
  | pair A B a b R => exact (Embedded.tensor pick finish a b).down R

def WordSum.series (z : WordSum p m C M) : Series C (∀ i, z.space i) z.count :=
  Coordinates.plan z.space fun i => (z.word i).embedded pick finish

def WordSum.embedded (z : WordSum p m C M) : Embedded C M :=
  (z.series pick finish).embedded.down z.relation

end QIso.Mixed
