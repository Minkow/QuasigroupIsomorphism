import Quasigroup.GeneratorNumber

/-! Sum the generator budgets on the fixed and exchanged blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.StarBlocks
open Congruence
universe u v w t
variable {I : Type u} [LinearOrder I] (E : I → Type v) [∀ i, Ring (E i)]
    [StarRing (∀ i, E i)]

namespace Matching
variable {E} (D : Matching E)

theorem output [Fintype I] [∀ i, Finite (E i)]
    (h : ∀ i, E i) (hs : star h = h) (hu : IsUnit h) (a : D.Ready h)
    (L : ∀ i, Set (E i)ˣ) (full : ∀ i, Subgroup.closure (L i) = ⊤)
    (b : I → ℕ) (c : ∀ i (t : D.mate i = i), (a i t).val.number ≤ b i)
    (d : ∀ i, (L i).ncard ≤ b i) :
    (D.solve h hs hu a L full).val.number ≤ ∑ i, b i := by
  unfold solve
  split
  · rename_i ok
    apply D.count (D.extract a ok) L b _ d
    intro i t
    letI := D.fixed i t
    exact le_trans (Answer.required (a i t) (ok i t)).le (c i t)
  exact Nat.zero_le _

end Matching
end QIso.StarBlocks


namespace QIso.StarBlocks
open Congruence Module
universe u v
variable {I : Type u} [LinearOrder I] [Fintype I] (K : I → Type v)
    [∀ i, Field (K i)] [∀ i, Finite (K i)] (m : I → ℕ) [∀ i, NeZero (m i)]

variable [StarRing (Product K m)]

theorem product_bound (h : Product K m) (hs : star h = h) (hu : IsUnit h)
    (b : I → ℕ) (fixed : ∀ i, Nat.card (K i) ^ m i * Nat.card (K i) ≤ b i)
    (exchanged : ∀ i, Nat.card (K i) ^ m i + m i * m i * Nat.card (K i) ≤ b i) :
    (semisimple K m h hs hu).val.number ≤ ∑ i, b i := by
  letI finite : ∀ i, Finite (Factors K m i) := fun i =>
    Finite.of_injective (fun a : Factors K m i => (a : (Fin (m i) → K i) → (Fin (m i) → K i)))
      (fun _ _ e => LinearMap.ext (congrFun e))
  refine (orbits K m).output h hs hu (fixedAnswers K m h hs hu)
    (fun i => Linear.generators (K i) (m i)) (fun i => Linear.full (K i) (m i)) b ?_
    (fun i => (Linear.count _ _).trans (exchanged i))
  intro i t
  letI := (orbits K m).fixed i t
  have c := Sesqui.simple_count (h i) (((orbits K m).projects t h).trans (congrFun hs i))
    (hu.map (Pi.evalRingHom (Factors K m) i))
  apply c.trans
  simpa only [Nat.card_fun,Nat.card_fin] using (show _ ≤ b i from fixed i)

end QIso.StarBlocks
