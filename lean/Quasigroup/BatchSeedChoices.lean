import Quasigroup.BatchSeedUnion

/-! Enumerate functions on the selected roots, followed by injectivity and range tests. Include the unique empty assignment. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSeed
open Glue Grow Finset
universe u v w t
variable {α : Type u} [Fintype α] {P : Table α} (V : Family P)
  {k : ℕ}
set_option maxHeartbeats 2300000

variable {β : Type u} [Fintype β] (J : Finset V.Names)

abbrev Choice (β : Type u) := ↥(pool V J) → β

def menu (β : Type u) [Fintype β] : List (Choice V J β) := Finset.univ.toList

theorem present_choice (r : Choice V J β) : r ∈ menu V J β := by simp [menu]

theorem count (β : Type u) [Fintype β] :
    (menu V J β).length = Fintype.card β ^ (pool V J).card := by
  rw [menu,Finset.length_toList,Finset.card_univ,Fintype.card_fun,Fintype.card_coe]

theorem cap {n : ℕ} (big : 0 < n) (t : Fintype.card β ≤ n) (h : Cap V k) :
    (menu V J β).length ≤ n^(J.card*k) := by
  rw [count]
  exact (Nat.pow_le_pow_left t _).trans (Nat.pow_le_pow_right big (small V h J))

def Pass (r : Choice V J β) (good : β → Prop) := Function.Injective r ∧ ∀ x, good (r x)

def permitted (r : Choice V J β) (ok : β → Bool) : Bool :=
  let D := (Finset.univ : Finset ↥(pool V J))
  decide ((D.image r).card = D.card) && D.toList.all (fun x => ok (r x))

omit [Fintype β] in
theorem permitted_iff (r : Choice V J β) (ok : β → Bool) :
    permitted V J r ok = true ↔ Pass V J r (fun y => ok y = true) := by
  simp only [permitted,Pass,Bool.and_eq_true,decide_eq_true_eq,Finset.card_image_iff,
    List.all_eq_true,Finset.mem_toList,Finset.mem_univ,true_implies]
  exact and_congr
    ⟨fun h _ _ e => h (mem_univ _) (mem_univ _) e,fun h _ _ _ _ e => h e⟩ Iff.rfl
end QIso.BatchSeed

