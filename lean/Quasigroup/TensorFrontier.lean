import Quasigroup.DeletedOrder
import Quasigroup.ImprimitiveSearch

/-! Separate the choice of a subgroup from splitting the representation.
A failed scan rules out systems of equal blocks and deleted permutation
modules on the actual candidate, with no order hypothesis on the latter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable {Q : Problem.{u,v,w} p} {s : Q.Input}
open Schreier CyclicScan

variable {k m : ℕ}
def Fits (Q : Problem.{u,v,w} p) (m : ℕ) := Q.a ≤ m ∧ Q.b ≤ m

theorem Fits.flip (h : Q.Fits m) : Q.flip.Fits m := ⟨h.2,h.1⟩

theorem Division.upper_fits (d : Q.Division s) (h : Q.Fits m) : d.upper.Fits m :=
  ⟨d.top.1.le.trans h.1,h.2⟩

theorem Division.lower_fits (d : Q.Division s) (h : Q.Fits m) : d.lower.Fits m :=
  ⟨d.bot.1.le.trans h.1,h.2⟩

abbrev Choose (p m k : ℕ) [Fact p.Prime] := ∀ Q : Problem.{u,v,w} p,
  Q.Input → Q.Fits m → Q.Base k → Q.Candidate

structure Hard (pick : Choose.{u,v,w} p m k) (Q : Problem.{u,v,w} p) (s : Q.Input)
    (fits : Q.Fits m) : Prop where
  stage : Q.Base k
  failed : NoSplit (pick Q s fits stage).H

universe i d
variable {I : Type i} [Fintype I]
  {D : Type d} [AddCommGroup D] [Module (ZMod p) D] [FiniteDimensional (ZMod p) D]
  {fits : Q.Fits m} {pick : Choose.{u,v,w} p m k}

theorem NoSplit.blocks {H : Subgroup Q.G} (h : NoSplit H) [Nontrivial I] [Nontrivial D]
    (e : Q.X ≃ₗ[ZMod p] (I → D)) : ¬ Permutes e H := by
  letI := Fintype.ofFinite Q.X
  exact fun t => h (imprimitive e t)

theorem Base.primitive (b : Q.Base k) [Nontrivial I] [Nontrivial D]
    (e : Q.X ≃ₗ[ZMod p] (I → D)) : ¬ Permutes e (⊤ : Subgroup Q.G) :=
  b.rigid.blocks e

theorem Hard.blocks (h : Hard pick Q s fits) [Nontrivial I] [Nontrivial D]
    (e : Q.X ≃ₗ[ZMod p] (I → D)) : ¬ Permutes e (pick Q s fits h.stage).H :=
  h.failed.blocks e

theorem Hard.deleted (h : Hard pick Q s fits) (high : 20*m ≤ k) [Nonempty I]
    (F : Deleted.Space p I →ₗ[ZMod p] Q.X) :
    ¬ Deleted.Model (pick Q s fits h.stage).H F :=
  fun t => deleted_cut t h.stage ((Nat.mul_le_mul_left 20 fits.1).trans high) h.failed

inductive Plan (pick : Choose.{u,v,w} p m k) (Q : Problem.{u,v,w} p) (s : Q.Input)
    (fits : Q.Fits m) where
  | small (cap : Q.imageSize ≤ p^k)
  | divide (d : Q.Division s)
  | hard (h : Hard pick Q s fits)

def inspect (pick : Choose.{u,v,w} p m k) (s : Q.Input) (fits : Q.Fits m) :
    Plan pick Q s fits := by
  letI := Fintype.ofFinite Q.X
  let L : List Q.X := Finset.univ.toList
  have all : ∀ x, x ∈ L := fun _ => Finset.mem_toList.mpr (Finset.mem_univ _)
  cases analyze s L all k with
  | small cap => exact .small cap
  | divide cut => exact .divide cut
  | large b =>
    cases tryPaid s L all (pick Q s fits b) b.pos with
    | inl cut => exact .divide cut
    | inr f => exact .hard ⟨b,f.down⟩

end Problem
end QIso.Tensor
