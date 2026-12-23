import Quasigroup.CallCostDigit

/-! Collect the exact sequence of charges along a flag. Its length is the original counter even when a negative answer stops the walk early. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

variable (F : ℕ → AddSubgroup M) (stable : ∀ j, InvariantUnder G (F j))
    (down : ∀ j, F (j+1) ≤ F j) (top : F 0 = ⊤) {e : ℕ}
    (f : ∀ j, j < e → letI := Section.layerAct (stable (j+1)) (stable j)
      Task G (Section.Layer (F (j+1)) (F j)) b)
    (P : Patch G M) (w : M) (r : Record A n b)

def plain (j : ℕ) (h : j < e) :
    letI := Section.layerAct (stable (j+1)) (stable j)
    Solver G (Section.Layer (F (j+1)) (F j)) := by
  letI := Section.layerAct (stable (j+1)) (stable j)
  exact erase (f j h)

def trace : ∀ j, j ≤ e → Record (fun g => A g ∧ P.error g - w ∈ F j) (n+j) b
  | 0, _ => r.change (fun g => by
      rw [top]; exact ⟨fun a => a.1,fun a => ⟨a,AddSubgroup.mem_top _⟩⟩)
  | j+1, hj =>
    let d := trace j (Nat.le_of_succ_le hj)
    let t := digit (stable (j+1)) (stable j) P w (f j hj) d (fun _ a => a.2)
    t.change fun _ => ⟨fun a => ⟨⟨a.1,down j a.2⟩,a.2⟩,fun a => ⟨a.1.1,a.2⟩⟩

theorem trace_result (j : ℕ) (h : j ≤ e) :
    (trace F stable down top f P w r j h).result =
      Calls.walk F stable down top (plain F stable f) P w r.result j h := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [trace,Calls.walk]
    simp only [Record.change,digit_result,ih]
    rfl

def run (bot : F e = ⊥) : Record (fun g => A g ∧ P.error g = w) (n+e) b :=
  (trace F stable down top f P w r e le_rfl).change fun _ => by
    rw [bot,AddSubgroup.mem_bot,sub_eq_zero]

theorem run_result (bot : F e = ⊥) :
    (run F stable down top f P w r bot).result =
    Calls.series F stable down top (plain F stable f) P w r.result bot := by
  simp only [run,Calls.series,Record.change,trace_result]

end QIso.CallCost

