import Quasigroup.RefineScanGrow
import Quasigroup.CyclicFieldSimple

/-! One generator displacement determines the invariant refinement throughout an irreducible module. No division by two occurs. -/
set_option autoImplicit false
namespace QIso.RefineScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [DecidableEq V] (S : List G)
set_option maxHeartbeats 620000

def witness (v : V) : G :=
  (S.find? fun g => decide (g • v ≠ v)).getD 1

def delta (v : V) := witness S v • v - v

theorem moved (v : V) (ex : ∃ g ∈ S, g • v ≠ v) : delta S v ≠ 0 := by
  obtain ⟨g,m,h⟩ := ex
  obtain ⟨y,e⟩ : ∃ y, (S.find? fun g => decide (g • v ≠ v)) = some y :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨g,m,decide_eq_true h⟩)
  rw [delta,witness,e,Option.getD_some,sub_ne_zero]
  simpa only [decide_eq_true_eq] using List.find?_some e

def compute (A : Deck V) (P : V → V → V) (v : V) : Values V :=
  let w := delta S v
  let C := A.cache (Y := fun _ => V) fun x => if x = w then -P w v else 0
  fill S P A A.entries.length {0,w} C

theorem compute_eq (A : Deck V) (P : V → V → V) (v : V)
    (gen : groupOf S = ⊤) (sp : Spans G (delta S v)) (B : V → V)
    (z : B 0 = 0) (fix : ∀ (g : G) x, B (g • x) = B x)
    (diff : ∀ x y, B (x+y) = B x + B y + P x y) :
    (compute S A P v).get = B := by
  letI := A.present
  let w := delta S v
  have add : w + v = witness S v • v := sub_add_cancel _ _
  have h := diff w v
  rw [add,fix] at h
  have val : -P w v = B w := by
    rw [eq_comm,←add_eq_zero_iff_eq_neg]
    apply add_right_cancel (b := B v)
    rw [zero_add]
    exact (show B w + P w v + B v = B w + B v + P w v by abel).trans h.symm
  funext x
  rw [compute,A.size]
  have hit : x ∈ cyclic S w :=
    sp (CyclicField.primary S w) (fun g => (closed S w).act g (by rw [gen]; trivial))
      (CyclicScan.self S w) x
  refine fill_eq S P fix diff _ _ _ _ ?_ x hit
  rw [Deck.cache_eq]
  intro y t
  change (if y = w then -P w v else 0) = B y
  by_cases j : y = w
  · rw [if_pos j,j,val]
  rw [if_neg j,(Finset.mem_insert.mp t).resolve_right (by simpa using j),z]

end QIso.RefineScan

