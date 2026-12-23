import Quasigroup.AgendaInitial
import Quasigroup.SourcePlanCapacity

/-! Repeated entries encode singleton witnesses. The same ordered pair enumeration is available on the extension of a chart. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Agenda Geometry.Stage Geometry.ZScale
variable {α : Type u} [Fintype α] {P : Table α}
  {H : Stage P} {s : Stack.Scale} {n z : ℕ} {p : Page H}
  {C D : Config P} {k : ℕ}

def pairs (X : Type u) [Fintype X] :=
  (univ : Finset X).toList.product (univ : Finset X).toList

theorem pairs_length (X : Type u) [Fintype X] : (pairs X).length = Fintype.card X^2 := by
  rw [pairs,list_length,length_toList,card_univ,pow_two]

theorem all_pairs {X : Type u} [Fintype X] (x y : X) : (x,y) ∈ pairs X :=
  List.mem_product.mpr ⟨mem_toList.mpr (mem_univ _),mem_toList.mpr (mem_univ _)⟩

def fast (H : Stage P) (z : ℕ) (d : H.Orbits × H.Orbits) := H.Rapid z {d.1,d.2}

def fastDec (H : Stage P) (z : ℕ) : DecidablePred (fast H z) := by
  intro d
  unfold fast Rapid
  infer_instance

theorem slow_of_scan (h : ∀ d ∈ pairs H.Orbits, ¬fast H z d) : H.Slow z := by
  intro T r
  have a := r.2.1
  have b := r.2.2.1
  rcases (by omega : T.card = 1 ∨ T.card = 2) with j|j
  · obtain ⟨x,rfl⟩ := card_eq_one.mp j
    apply h _ (all_pairs x x)
    simpa only [fast,insert_eq_of_mem (mem_singleton_self _)] using r
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp j
  exact h _ (all_pairs x y) r

def escapeDec (P : Table α) (S : Set α) (E : Setoid α) (m : ℕ) (x y : α) :
    Decidable (Glue.Escape P S E m x y) := by
  letI : DecidablePred (Glue.Small P S E m) := fun _ => Nat.decLe _ _
  exact decidable_of_iff
    (Glue.Small P S E m x ∧ Glue.Small P S E m y ∧
      m < (P.gen (S ∪ Glue.block E x ∪ Glue.block E y)).ncard)
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.left,h.right,h.large⟩⟩

def blockDec (W : Chart p n z) (d : ↥W.U.extension × ↥W.U.extension) :
    Decidable (LargePair W.U d.1 d.2) :=
  escapeDec _ _ _ _ _ _

end QIso.SourcePlan

