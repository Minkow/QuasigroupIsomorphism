import Quasigroup.WindowRunFresh
import Quasigroup.SceneFrame

/-! Select a mark by scanning a list of available directions. The tests compare three pairs of ranks. Distinctness of the two endpoints follows from independence of the four-element list. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Geometry Geometry.Walk
variable {A : Type u} [DecidableEq A] {names : List A} {s : ℕ}

def interior (ρ : Finset A → ℕ) (a b c : A) : Bool :=
  decide (ρ (insert c {a,b}) = ρ {a,b} ∧
    ρ (insert c {a}) ≠ ρ {a} ∧ ρ (insert c {b}) ≠ ρ {b})

def tip (ρ : Finset A → ℕ) (L : List A) (a b : A) :=
  (L.find? (interior ρ a b)).getD a

theorem inside (R : Rank A) (a b c : A) :
    interior R.r a b c = true ↔ R.Interior ∅ a b c := by
  rw [interior,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.on,h.first,h.second⟩⟩

theorem marked (R : Rank A) {a b : A}
    (e : ∃ c ∈ names, R.Interior ∅ a b c) :
    R.Interior ∅ a b (tip R.r names a b) := by
  unfold tip
  cases v : names.find? (interior R.r a b) with
  | none =>
    obtain ⟨c,hc,h⟩ := e
    exact (List.find?_eq_none.mp v c hc ((inside R a b c).mpr h)).elim
  | some c => exact (inside R a b c).mp (List.find?_some v)

theorem two (R : Rank A) (l : List A) (len : l.length = 4) (fresh : R.Adds ∅ l) :
    l[0]'(by omega) ≠ l[1]'(by omega) := by
  rcases l with _|⟨a,_|⟨b,t⟩⟩
  · simp at len
  · simp at len
  change a ≠ b
  rintro rfl
  exact fresh.out (by simp)

end QIso.WindowRun

