import Quasigroup.CutSample

/-! A list computation finds all independent rows. The truth of a negative test is never used on a deleted coordinate. -/
set_option autoImplicit false
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))

open Short
variable (L : List G) (K : I → List G)

variable [∀ i, DecidableEq (X i)]

def scan (s : List I) := select (dead π L) (test π L K) s

variable (gen : groupOf L = ⊤) (ker : ∀ i, groupOf (K i) = (π i).ker)
include q onto gen ker

theorem scanned (s : List I) : Reps s (scan π L K s) (scalar π) ⊤ :=
  representatives _ _ _ _ s (dead_iff π q onto L gen)
    (fun _ a => test_iff π q onto L K gen ker a)

theorem choice [DecidableEq I] {s : List I} (all : ∀ i, i ∈ s) :
    Choice π (scan π L K s).toFinset := by
  have r := scanned π q onto L K gen ker s
  constructor <;> simp only [List.mem_toFinset]
  · exact r.live
  · exact List.inj_on_of_nodup_map r.nodup
  exact fun i => r.covers i (all i)

theorem complete [DecidableEq I] {s : List I} (all : ∀ i, i ∈ s) :
    Function.Surjective (sample π (scan π L K s).toFinset) :=
  Choice.full q onto (choice π q onto L K gen ker all)

end QIso.Cut

