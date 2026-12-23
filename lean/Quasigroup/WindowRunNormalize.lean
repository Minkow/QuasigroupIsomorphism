import Quasigroup.WindowRunSelection

/-! The label of a short word is the first matching entry. Neither the specification nor the algorithm needs any equality test outside the prescribed length. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
variable [AddCommGroup G] {W : Window G} {C : Finset G}

def label (L : List G) (test : G → G → Bool) (a : G) :=
  (L.find? (test a)).getD 0

structure Dictionary (W : Window G) (r : ℕ) (L : List G) : Prop where
  short : ∀ a ∈ L, W.size a ≤ r
  hit : ∀ a, W.size a ≤ r → ∃ x ∈ L, W.view x = W.view a

def AgreesOn (W : Window G) (r : ℕ) (test : G → G → Bool) : Prop :=
  ∀ a b, W.size a ≤ r → W.size b ≤ r → (test a b = true ↔ W.view a = W.view b)

omit [AddCommGroup G] in
theorem scan_eq (L : List G) (u v : G → Bool) (h : ∀ x ∈ L, u x = v x) :
    L.find? u = L.find? v := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.find?_cons,List.find?_cons,h a List.mem_cons_self,
      ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

namespace Dictionary
variable {L : List G} {test : G → G → Bool} (d : Dictionary W r L)
  (good : AgreesOn W r test)
include d good

theorem correct {a : G} (ha : W.size a ≤ r) :
    W.view a = W.view (label L test a) := by
  obtain ⟨x,h,e⟩ := d.hit a ha
  rw [label]
  cases t : L.find? (test a) with
  | none => exact (List.find?_eq_none.mp t x h ((good _ _ ha (d.short _ h)).mpr e.symm)).elim
  | some b =>
    exact (good _ _ ha (d.short _ (List.mem_of_find?_eq_some t))).mp
      (List.find?_some t)

theorem equal {a b : G} (ha : W.size a ≤ r) (hb : W.size b ≤ r) :
    W.view a = W.view b ↔ label L test a = label L test b := by
  constructor
  · intro e
    rw [label,label,scan_eq L (test a) (test b) ?_]
    intro x hx
    exact Bool.eq_iff_iff.mpr (by rw [good _ _ ha (d.short _ hx),good _ _ hb (d.short _ hx),e])
  intro e
  exact (d.correct good ha).trans ((congrArg W.view e).trans (d.correct good hb).symm)

end Dictionary

end QIso.WindowRun

