import Quasigroup.WindowRunCodes

/-! Check associativity using two words of length at most twice the radius parameter. No operation on a global quotient of all words is required. -/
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
namespace Coding
variable (c : Coding W r C)

theorem assoc (x y z : ↥C) : c.sum (c.sum x y) z = c.sum x (c.sum y z) := by
  apply Subtype.ext
  change W.view (c.word (c.sum x y) + c.word z) = W.view (c.word x + c.word (c.sum y z))
  rw [W.merge (c.valid _) (c.added x y) (c.valid z) (c.valid z) (c.read_sum x y) rfl,
    W.merge (c.valid x) (c.valid x) (c.valid _) (c.added y z) rfl (c.read_sum y z),add_assoc]

theorem comm (x y : ↥C) : c.sum x y = c.sum y x :=
  Subtype.ext (congrArg W.view (add_comm (c.word x) (c.word y)))

theorem left (x : ↥C) : c.sum c.origin x = x := by
  apply Subtype.ext
  change W.view (c.word c.origin + c.word x) = x.val
  rw [W.merge (c.valid _) (W.zero.le.trans (Nat.zero_le _)) (c.valid x) (c.valid x)
      c.read_zero rfl,zero_add,c.read]

theorem cancel (x : ↥C) : c.sum (c.inverse x) x = c.origin := by
  apply Subtype.ext
  change W.view (c.word (c.inverse x) + c.word x) = W.view 0
  rw [W.merge (c.valid _) ((W.neg _).le.trans (c.valid x)) (c.valid x) (c.valid x)
      (c.read_neg x) rfl,neg_add_cancel]

def group : AddCommGroup ↥C :=
  letI : Zero ↥C := ⟨c.origin⟩
  letI : Add ↥C := ⟨c.sum⟩
  letI : Neg ↥C := ⟨c.inverse⟩
  { add_assoc := c.assoc
    add_comm := c.comm
    zero_add := c.left
    add_zero x := (c.comm x _).trans (c.left x)
    neg_add_cancel := c.cancel
    nsmul := nsmulRec
    zsmul := zsmulRec }

def space : letI := c.group; W.Space ↥C r :=
  letI := c.group
  { rep := c.word
    short := c.short
    zero := c.read_zero
    plus := c.read_sum
    unique := by
      intro x y h
      exact Subtype.ext ((c.read x).symm.trans (Eq.trans h (c.read y))) }

theorem code : letI := c.group; c.space.code = (↑C : Set G) := by
  letI := c.group
  ext x
  rw [Space.code_iff]
  constructor
  · rintro ⟨i,rfl⟩
    exact c.seen _
  exact fun hx => ⟨⟨x,hx⟩,c.read _⟩

end Coding

end QIso.WindowRun

