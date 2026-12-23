import Quasigroup.FlagFrameFiltration

/-! Changing a single flag edits exactly one row of the ledger. The group of the new flags tests the old constraints and the replacement interval together. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}
namespace Atlas
variable (F : Atlas A)
variable [Fintype I]
variable {t : ℝ} {i : I}

def Narrow (τ t : ℝ) (P : F.stabilizer → Prop) :=
  ∃ H : Atlas A, FlagBudget.Move τ F.record H.record t ∧ H.stabilizer ≤ F.stabilizer ∧
    ∀ g : F.stabilizer, g.val ∈ H.stabilizer ↔ P g

theorem change_record (H : Flag (A i)) :
    ∃ P Q, F.record = P ++ [row (F i).entries] ++ Q ∧
      record (Function.update F i H) = P ++ [row H.entries] ++ Q := by
  obtain ⟨l,r,e⟩ := List.append_of_mem (show i ∈ (univ : Finset I).toList by simp)
  have nd := List.nodup_append.mp (e ▸ (Finset.nodup_toList univ) :
    (l++i::r).Nodup)
  let a := fun j => row (F j).entries
  let b := fun j => row (Function.update F i H j).entries
  have f : l.map b = l.map a := List.map_congr_left fun j m => by
    simp only [a,b,Function.update_of_ne (nd.2.2 j m i (.head _))]
  have g : r.map b = r.map a := List.map_congr_left fun j m => by
    have u : j ≠ i := fun e => nd.2.1.notMem (e ▸ m)
    simp only [a,b,Function.update_of_ne u]
  refine ⟨l.map a,r.map a,?_,?_⟩
  · change (univ : Finset I).toList.map a = _
    simp [e,a]
  change (univ : Finset I).toList.map b = _
  rw [e,List.map_append,List.map_cons,f,g]
  simp [b]

theorem edit {l r L M : Row (A i)} (src : (F i).entries = l++L++r)
    (valid : Chain ⊥ (l++M++r) ⊤) (bill : FlagBudget.Rule τ (row L) (row M) t)
    (sub : ∀ g, accepts M g → accepts L g) :
    F.Narrow τ t (fun g => accepts M (g.val i)) := by
  let W : Flag (A i) := ⟨_,valid⟩
  let H : Atlas A := Function.update F i W
  obtain ⟨P,Q,h,k⟩ := F.change_record W
  have hi : (H i).entries = l++M++r := by simp [H,W]
  have rest (j) (hj : j ≠ i) : H j = F j := Function.update_of_ne hj _ _
  refine ⟨H,⟨P,Q,row l,row r,_,_,bill,?_,?_⟩,?_,?_⟩
  · simp only [h,src,row,List.map_append]
  · simpa only [W,row,List.map_append] using k
  · intro g m j
    have y := m j
    by_cases a : j = i
    · subst j
      rw [hi] at y
      rw [src]
      change accepts _ _
      change accepts _ _ at y
      simp only [accepts_append] at y ⊢
      exact ⟨⟨y.1.1,sub _ y.1.2⟩,y.2⟩
    rwa [← rest j a]
  intro g
  rw [H.member]
  constructor
  · intro v
    have y := v i
    rw [hi,accepts_append,accepts_append] at y
    exact y.1.2
  intro v j
  have y := (F.member _).mp g.property j
  by_cases a : j = i
  · subst j
    rw [hi,accepts_append,accepts_append]
    rw [src,accepts_append,accepts_append] at y
    exact ⟨⟨y.1.1,v⟩,y.2⟩
  rwa [rest j a]

end Atlas

end QIso.FlagFrame

