import Quasigroup.JointLinearProbe
import Quasigroup.JointDecoderCount

/-! After the small-index structure theorem, only a negative outcome of the intrinsic shear test calls a separate coordinate routine. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

open Invariants

def Criterion (Q : Problem.{u,v,w} p) :=
  ∃ A : Q.Anchor, ¬ LinearType A.R → A.ContainsDerived

theorem Criterion.enough (h : Q.Criterion) : Q.EnvelopeCriterion := by
  obtain ⟨A,d⟩ := h
  exact ⟨A,or_iff_not_imp_left.mpr d |>.elim (fun y => y.derived A) id⟩

structure FormDecoder (p m k c : ℕ) [Fact p.Prime] where
  high : 20*m ≤ k
  cost : 1 ≤ c
  theory : ∀ Q : Problem.{u,v,w} p, Q.Fits m → Q.Base k → Q.Criterion
  read : ∀ (Q : Problem.{u,v,w} p) (_ : Q.Fits m) (_ : Q.Base k)
    (A : Q.Anchor) (_ : A.Ready m k) (S : Twins.Generators A.R),
    S.list.length ≤ Q.rounds → ¬ LinearType A.R → A.Active m c

namespace FormDecoder
variable (D : FormDecoder.{u,v,w} p m k c)

def decoder : Decoder.{u,v,w} p m k c where
  high := D.high
  cost := D.cost
  theory Q f a := (D.theory Q f a).enough
  read Q f a A r S n :=
    let P := A.probe (c := c) a f D.high r S
    if h : P.test = true then P.recover h
    else D.read Q f a A r S n (mt P.correct.mpr h)

theorem positive (f : Q.Fits m) (a : Q.Base k) (A : Q.Anchor)
    (r : A.Ready m k) (S : Twins.Generators A.R) (n : S.list.length ≤ Q.rounds)
    (h : LinearType A.R) : (D.decoder.read Q f a A r S n).U = ⊤ := by
  let P := A.probe (c := c) a f D.high r S
  simp only [decoder]
  split
  · exact P.entire _
  rename_i m
  exact False.elim (m (P.correct.mpr h))

theorem correct (s : Q.Input) (f : Q.Fits m) (d : D.decoder.Transport)
    (B : Track.{u,t} p m Q.G) (v : Q.M) :
    (D.decoder.solve s f d B v).calls ≤ (max 1 m)^2*p^(8*m) ∧
    ∀ g, Q.P.error g = v ↔ (D.decoder.solve s f d B v).reply.val.denotes g :=
  D.decoder.correct s f d B v

end FormDecoder

end QIso.Tensor.Problem
