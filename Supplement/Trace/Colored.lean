import Supplement.Trace.Outer
import Supplement.Trace.Certificate
import Supplement.Colors.Search

/-!
# Closing all retained leaves of a colored comparison

The verifier constructs the state of each terminal comparison from its
own point-action registers. No answer, subgroup or witness is supplied
by the stream.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Trace
open Equiv Short Schreier Glue Follow Agenda KnownBoard Colors
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
  (P Q : Table (Fin n))

theorem plain_certificate :
    Certificate (plain law w P Q) (recordOf law w P Q)
      (¬ ∃ g, P.Iso Q g) (Rebuilt.limit n c ε) :=
  ⟨plain_reads law w P Q,length_le law w P Q⟩

theorem empty_state {G : Type} [Group G] (s : Schreier.State G) :
    s.isNone = true ↔ ¬ ∃ g, (reply s).denotes g := by
  cases s with
  | none => simp [reply,Reply.denotes]
  | some a =>
    obtain ⟨r,L⟩ := a
    exact iff_of_false (by simp) (not_not.mpr
      ⟨r,mem_coset.mpr ⟨_,Subgroup.one_mem _,mul_one _⟩⟩)

variable {X : Type} [Fintype X] [MulAction (Perm (Fin n)) X]
  {Z : Type v} (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def closes (a : Leaf (script law w P Q)) :=
  (filterLeaf law w P Q f h cap a).state.isNone

def colored := replay (tagged (script law w P Q)) (closes law w P Q f h cap)
  (Stack.fuel coeff n) .start

theorem all_close :
    (∀ a ∈ leaves law w P Q, closes law w P Q f h cap a = true) ↔
      ¬ ∃ g, P.Iso Q g ∧ Preserves f h g := by
  constructor
  · rintro s ⟨g,i,col⟩
    obtain ⟨a,m,t⟩ := (covers law w P Q g).mp i
    exact (empty_state _).mp (s a m)
      ⟨g,((filterLeaf law w P Q f h cap a).correct g).mp ⟨t,col⟩⟩
  intro u a m
  apply (empty_state _).mpr
  rintro ⟨g,b⟩
  obtain ⟨t,col⟩ := ((filterLeaf law w P Q f h cap a).correct g).mpr b
  exact u ⟨g,(covers law w P Q g).mpr ⟨a,m,t⟩,col⟩

theorem colored_reads :
    Reads (colored law w P Q f h cap) (recordOf law w P Q)
      (¬ ∃ g, P.Iso Q g ∧ Preserves f h g) := by
  have t := replay_reads (retained_size (potential law w P Q))
    (closes law w P Q f h cap) (fuel_ok w P Q)
  rw [retained_code] at t
  exact t.iff (all_close law w P Q f h cap)

theorem colored_certificate :
    Certificate (colored law w P Q f h cap) (recordOf law w P Q)
      (¬ ∃ g, P.Iso Q g ∧ Preserves f h g) (Rebuilt.limit n c ε) :=
  ⟨colored_reads law w P Q f h cap,length_le law w P Q⟩

end QIso.Supplement.Trace
