import Quasigroup.DerivedRun
import Quasigroup.PerfectResidue

/-! Test stability in the reverse direction only. Returning the old list
avoids deeper commutator expressions when the next group coincides. -/
set_option autoImplicit false
namespace QIso.NormalList
open Subgroup Schreier Short
universe u
variable {G : Type u} [Group G] {S T U : List G} {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

open Separation

def halt (member : G → List G → Bool) (S : List G) (b : ℕ) : ℕ → List G → ℕ × List G
  | 0, T => (0,T)
  | n+1, T =>
    let U := derive member S b T
    if T.all (fun g => member g U) then (0,T)
    else
      let x := halt member S b n U
      (x.1+1,x.2)

def fast (member : G → List G → Bool) (S : List G) (b : ℕ) :=
  (halt member S b b (select member S)).2

structure Stopped (H : Subgroup G) (n : ℕ) (r : ℕ × List G) : Prop where
  time : r.1 ≤ n
  exact : groupOf r.2 = derived H r.1
  final : groupOf r.2 = derived H n
  first : ∀ i < r.1, ¬ Perfect (derived H i)

variable [Finite G] {b : ℕ} (room : Nat.card G < 2^(b+1)) (gen : groupOf S = ⊤)
include ok room gen

theorem halts (n : ℕ) (T : List G) [(groupOf T).Normal] :
    Stopped (groupOf T) n (halt member S b n T) := by
  induction n generalizing T with
  | zero => exact ⟨le_rfl,rfl,rfl,by simp [halt]⟩
  | succ n ih =>
    let U := derive member S b T
    have e : groupOf U = ⁅groupOf T,groupOf T⁆ := (step ok gen room T).1
    have test : T.all (fun g => member g U) = true ↔ Perfect (groupOf T) := by
      rw [List.all_eq_true]
      simp only [ok,e]
      exact ⟨fun h => le_antisymm (commutator_le_self _) ((closure_le _).mpr (fun _ m => h _ m)),
        fun h g m => h.symm ▸ (subset_closure m : g ∈ groupOf T)⟩
    rw [halt]
    dsimp only
    split
    · rename_i h
      exact ⟨Nat.zero_le _,rfl,((test.mp h).stays _).symm,by simp⟩
    rename_i h
    haveI : (groupOf U).Normal := by rw [e]; infer_instance
    have q := ih U
    rw [e] at q
    have shift' := Separation.shift (groupOf T)
    refine ⟨Nat.succ_le_succ q.time,q.exact.trans (shift' _).symm,
      q.final.trans (shift' _).symm,?_⟩
    rintro (_|i) hi
    · exact fun f => h (test.mpr f)
    rw [shift']
    exact q.first i (Nat.lt_of_succ_lt_succ hi)

theorem fast_correct :
    groupOf (fast member S b) = derived (⊤ : Subgroup G) b := by
  have s := (generates ok S).trans gen
  haveI : (groupOf (select member S)).Normal := by rw [s]; infer_instance
  exact (halts ok room gen b _).final.trans (congrArg (fun H => derived H b) s)

end QIso.NormalList
