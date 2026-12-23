import Quasigroup.PrimaryTests

/-! A rigid failure is checked before the prime loop. This order is also correct on the trivial group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable (sq : Squarefree n) (kill : ∀ x : X, n • x = 0)
open Flatten ScalarOrbit
variable (u : X ≃+ Y) (L : List (Condition X Y))

def tests (i : Key n) := L.map (lower u i)

theorem length (i : Key n) : (tests u L i).length = L.length := List.length_map _

theorem count (i : Key n) :
    Fintype.card (Doubling.Index (tests u L i)) = L.length + 1 := by
  rw [Doubling.forms,length]

include sq kill

theorem exact (a : AddAut X) :
    Loose (a.trans u) L ↔
      .fail ∉ L ∧ ∀ i : Key n, Doubling.accepts (tests u L i) (aut i a) := by
  constructor
  · intro h
    refine ⟨fun v => h _ v,?_⟩
    intro i t ht
    obtain ⟨c,e,rfl⟩ := List.mem_map.mp ht
    cases c with
    | fail => exact (show False from h _ e).elim
    | linear A B => exact (test_map sq kill u a A B).mp (h _ e) i
    | quad p q r => exact (test_form sq kill u a p q r).mp (h _ e) i
  rintro ⟨t,h⟩ c hc
  have w (i : Key n) := h i (lower u i c) (List.mem_map.mpr ⟨c,hc,rfl⟩)
  cases c with
  | fail => exact (t hc).elim
  | linear A B => exact (test_map sq kill u a A B).mpr w
  | quad p q r => exact (test_form sq kill u a p q r).mpr w

end QIso.Primary

