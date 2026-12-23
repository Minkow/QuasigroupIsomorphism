import Quasigroup.NameLiftObtain

/-! A prefix of the comparison must retain all genuine parameters and move each pair they prescribe. No converse is assumed at an intermediate round. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameLift
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard
universe u v w t
variable {G : Type u} [Group G] {I J X Y Z W : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 320000

structure Pass (P : G → Prop) (R : G → I → J → Prop) (n : ℕ) (b : Range G) where
  way : b.Way I J
  short : b.S.length ≤ 6*costLog n^2
  stays : ∀ g, P g → b.has g
  carries : ∀ g, ∀ p : b.has g, P g → ∀ i j, R g i j → way.map g p i = j

inductive Track (P : G → Prop) (R : G → I → J → Prop) (n : ℕ)
  | dead (no : ∀ g, ¬P g)
  | live (b : Range G) (p : Pass P R n b)

structure Bill (T : Type u) (m n c : ℕ) (ε : ℝ) where
  data : T
  spent : ℕ
  le : (spent:ℝ) ≤ m * budget n c ε

namespace Bill
variable {T U : Type u} {m : ℕ}

def just (x : T) : Bill T 0 n c ε := ⟨x,0,by simp⟩

def unit (x : T) : Bill T 1 n c ε :=
  ⟨x,0,by simp only [Nat.cast_zero,Nat.cast_one,one_mul]; unfold NameBoard.budget; positivity⟩

def attach (r : Bill T m n c ε) (f : T → Bill U 1 n c ε) :
    Bill U (m+1) n c ε :=
  let v := f r.data
  ⟨v.data,r.spent + v.spent,by
    rw [Nat.cast_add,Nat.cast_add,add_mul]
    exact add_le_add r.le v.le⟩

def map (r : Bill T m n c ε) (f : T → U) : Bill U m n c ε :=
  ⟨f r.data,r.spent,r.le⟩

def ofResponse {P : G → Prop} (r : Response P n c ε)
    (f : ∀ s, (reply s).Correct P → Compact n s → T) : Bill T 1 n c ε :=
  ⟨f r.state r.correct r.compact,r.spent,by simpa only [Nat.cast_one,one_mul] using r.paid⟩
end Bill

end QIso.NameLift

