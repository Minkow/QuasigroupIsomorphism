import Quasigroup.FlagScanDeck

/-! Keep enumerations on all the actual composition factors. Splicing only pairs the records, and changing the proof of the quotient action entails no new group search. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

structure Equipped (p : ℕ) [Fact p.Prime] (G V : Type u) [Group G] [AddCommGroup V]
    [Module (ZMod p) V] [DistribMulAction G V] where
  flag : Series p G V
  order : Deck flag.I
  layer : ∀ i, Deck (flag.A i).V

namespace Equipped
variable [FiniteDimensional (ZMod p) V]

def nil (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (G : Type u) [Group G]
    [DistribMulAction G V] [Subsingleton V] : Equipped p G V where
  flag := Series.empty G p V
  order := Deck.ofList (X := ULift.{u} (Fin 0)) ([] : List (ULift.{u} (Fin 0))) isEmptyElim
  layer i := isEmptyElim (show ULift.{u} (Fin 0) from i)

def leaf (A : Deck V) [Nontrivial V] (irr : ¬ Reducible (⊤ : Subgroup G) p V) :
    Equipped p G V where
  flag := Series.single irr
  order := Deck.ofList (X := PUnit.{u+1}) ([PUnit.unit] : List (PUnit.{u+1})) (by rintro ⟨⟩; simp)
  layer _ := A

def pair : letI := Finest.sub h
           letI := Finest.quot h
           Equipped p G D → Equipped p G (V ⧸ D) → Equipped p G V := by
  letI := Finest.sub h
  letI := Finest.quot h
  intro A B
  refine ⟨Series.splice h A.flag B.flag,A.order.sum B.order,?_⟩
  rintro (i|j)
  · exact A.layer i
  · exact B.layer j

def join : letI := Finest.sub h
           letI := FlagScan.action h
           Equipped p G D → Equipped p G (V ⧸ D) → Equipped p G V := by
  rw [action_eq]
  exact pair h

end Equipped

end QIso.FlagScan

