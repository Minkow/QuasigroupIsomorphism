import Quasigroup.VectorChainReady

/-! A cut produces one task per representative. Supply any complete coset on the last board and any valid solvers for the lifting steps. The resulting output is for the original group, including the empty case. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan VectorModel Subgroup Isolation
universe u v
variable {G : Type u} [Group G] [Finite G] {J : Subgroup G}
    {L : List G × List G} {r b t : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y} {m : ℕ}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8192
open Separation
variable {Z : KernelScan.Output G} {p : ℕ}
variable (h : Ready Z b r p) (A : Stage G)

structure Job (g : G) where
  lift : (branchAt sz base pos h A g).route.need
  terminal : (branchAt sz base pos h A g).last.board.Answer

variable (run : ∀ g, Job sz base pos h A g)

def resolve (g : G) : (atRep A Z.cut.J g).board.Answer :=
  (branchAt sz base pos h A g).apply (run g).lift (run g).terminal

def submit : A.board.Answer :=
  merge sz base h.split A (resolve sz base pos h A run)

def batch := packed sz base h.split A (resolve sz base pos h A run)

theorem summary (mass : Nat.card G ≤ 2^b) :
    let f := submit sz base pos h A run
    let X := batch sz base pos h A run
    (Schreier.reply f.val).Correct A.board.Match ∧ X.length ≤ r ∧
    (∀ g T, f.val = some (g,T) → T.length ≤ b) ∧
    ∀ g T, Records.join X = some (g,T) → T.length+1 ≤ r*(b+1) :=
  ⟨(submit sz base pos h A run).property,branches sz base h.split A _,
    fun _ _ e => output sz base h.split A _ mass e,
    fun _ _ e => intermediate sz base h.split A _ mass e⟩

def direct (g : G) : Job sz base pos h A g :=
  let F := branchAt sz base pos h A g
  let bg := cutBase base Z.cut.J
  let all := all_keys h.split.2.2.1
  ⟨F.route.slow,F.direct (enough h.valid sz bg all 0) all (Sims.decides sz bg)⟩

theorem direct_eq :
    submit sz base pos h A (direct sz base pos h A) = assembled sz base pos h A := rfl

end QIso.VectorChain

