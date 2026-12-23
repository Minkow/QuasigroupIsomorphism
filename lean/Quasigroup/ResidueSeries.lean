import Quasigroup.ThroughSeries
import Quasigroup.DerivedHalt
import Quasigroup.ResidueControl

/-! Extract the whole series without input generators for any
of its terms. The input bases refer only to G and the large quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

open Shifts Short
variable {C : Type u} [Group C] {π : G →* C} {b t d : ℕ} {A : Finset ℕ}
  [Finite G] {X : Type v} {Y : Type w} [Finite X] [Finite Y]
  [MulAction C X] [MulAction G Y] [DecidableEq X] [DecidableEq Y]
  {U : List X} {V : List Y} {m : ℕ}
  (sizeC : Nat.card X ≤ m) (sizeG : Nat.card Y ≤ d)
  (baseC : Sims.Base (⊤ : Subgroup C) U) (baseG : Sims.Base (⊤ : Subgroup G) V)
  {S : List G} (gen : groupOf S = ⊤) (room : Nat.card G < 2^(b+1))
  (cap : Cap A d) (e : Endpoint π b t A)

def root (π : G →* C) (U : List X) (V : List Y) (m d b : ℕ) (S : List G) :=
  let T := NormalList.fast (Sims.member V d) S b
  (Sims.lifter π U V (m+d) T).kernel

include sizeC sizeG baseC baseG gen room in
theorem root_correct :
    groupOf (root π U V m d b S) = removed π b ∧
      (root π U V m d b S).length ≤ (U.length+V.length)*(m+d) := by
  let T := NormalList.fast (Sims.member V d) S b
  have k := (Sims.lifter_exact π U V (Nat.add_le_add sizeC sizeG) baseC baseG T).kernel
  have eq : groupOf T = finalPart G b :=
    NormalList.fast_correct (Sims.decides sizeG baseG) room gen
  rw [eq] at k
  exact ⟨k,Sims.kernel_length π U V _ T⟩

namespace Endpoint

def chain : Board.Series (A.card*d) ⊥ (removed π b) t :=
  series cap (Sims.member V d) (Sims.decides sizeG baseG) S gen b room
    (root π U V m d b S) (root_correct sizeC sizeG baseC baseG gen room).1 e.stops
    (base_power baseG sizeG e.primes)

def route (a : Board G) : Board.Route a (removed π b) (A.card*d) t :=
  (e.chain sizeC sizeG baseC baseG gen room cap).start _ (Sims.decides sizeG baseG) a

def transport (a : Board G) : a.Answer :=
  Board.through (paired π (finalPart G b)) (onto π _ e.full) (kernel π _).le
    U V m d sizeC sizeG baseC baseG S gen (e.chain sizeC sizeG baseC baseG gen room cap) a

theorem answer (a : Board G) {D : ℕ} (budget : a.weight (A.card*d) ≤ 2^D) :
    let r := e.route sizeC sizeG baseC baseG gen room cap a
    let ans := e.transport sizeC sizeG baseC baseG gen room cap a
    r.last.Fixed (removed π b) ∧ r.last.degree ≤ 2^(D*9^t) ∧
      (Schreier.reply ans.val).Correct a.Match := by
  intro r ans
  exact ⟨r.fixed,r.bit_bound budget,ans.property⟩

end Endpoint

end QIso.Separation
