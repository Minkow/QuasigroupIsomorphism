import Quasigroup.FibreWindowPair
import Quasigroup.FibreWindowColor

/-! A root entry first locates a root transporter, then asks a single color question. Both the representative and its generators return through the quotient map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

variable [DecidableEq I] (d : ℕ) (v w : Space L.D)
open Laws

open FibreMeter
variable [Fintype I] [∀ i, Finite (E i)] [Fintype J] [DecidableEq J]
    (P : Lift π) {r : Rate} {m : ℕ}
    (C : ∀ i : Index I d, Colors (S.Over i.val) r m)
    (len : ∀ i : Index I d, Nat.card (Window L i.val d) ≤ m)

def single (T : List π.range) (i : Index I d) (u : H) : r.Shot π.range :=
  let z := compareSets (U.onQuotient S i.val d) (keysAt S P T i) (positions L d i.val)
    (paint L d i.val v) (paint L d i.val (U.affine u⁻¹ w)) (C i)
  ⟨Records.shift (π.rangeRestrict u) (Sims.push (down S i.val) z.state),z.weight,z.paid⟩

def item : Item π.range (Index I d) (Index I d) r := fun b T i j =>
  match route S P T i b j with
  | none => r.idle none
  | some u => single U S d v w P C T i u

include len in
theorem valid : (grid U S d v w).Sound (FibreMeter.erase (item U S d v w P C)) := by
  intro b T i j g
  unfold FibreMeter.erase item
  cases e : route S P T i b j with
  | none =>
    refine ⟨?_,False.elim⟩
    rintro ⟨m,x,rfl,hx,_⟩
    exact (missed S P T i b j e x m hx).elim
  | some u =>
    have h := compareSets_ok (U.onQuotient S i.val d) (keysAt S P T i) (positions L d i.val)
      (paint L d i.val v) (paint L d i.val (U.affine u⁻¹ w)) (C i)
      (includes L d i.val) ((length L d i.val).trans_le (len i))
    dsimp only
    rw [selected U S d v w i j u g P T b e]
    simp only [single,Records.shift_eq,Sims.push_iff]
    exact exists_congr fun q => and_congr_left' (h q)

end QIso.FibreWindow

