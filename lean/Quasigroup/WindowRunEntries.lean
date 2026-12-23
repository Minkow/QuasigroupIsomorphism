import Quasigroup.WindowRunStates

/-! Count the products traversed before removing duplicate translated vectors. This expression measures all rounds, even when the state has already stopped changing. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window

variable [Fintype Ω] [DecidableEq G] [NeZero p]

namespace Input
variable (T : Input Ω G p r)

def offered (i : ℕ) :=
  T.queries.length * ((T.run i) ×ˢ (univ : Finset (Scalars p r))).card

def translations := ∑ i ∈ Finset.range (steps T.names.length r), T.offered i

theorem offered_eq (i : ℕ) :
    T.offered i = (T.names.length*T.names.length)^r * ((T.run i).card * p^r) := by
  have e : (T.names.product T.names).length = T.names.length*T.names.length :=
    List.length_product _ _
  rw [offered,queries,Numbering.word_count,e,card_product,card_univ]
  simp [Scalars,ZMod.card]

end Input

def allotment (N p r : ℕ) :=
  steps N r * ((N*N)^r * ((N+1)^r * p^r))

theorem entries [Nonempty Ω] [AddCommGroup G] [Fintype G]
    {W : Window G} {X : Ω → G} {D : Data Ω G p r}
    (d : D.Sound W X) (Q : W.Selection X r) (hP : ∀ x : G, p • x = 0)
    (len : D.words.length = (D.names.length+1)^r) :
    D.input.translations ≤ allotment D.names.length p r := by
  let m := d.represents Q.room hP
  let q := (d.local_view Q.room).agrees.selection Q
  let b := (D.names.length*D.names.length)^r * ((D.names.length+1)^r * p^r)
  have e (i : ℕ) : D.input.offered i ≤ b := by
    rw [Input.offered_eq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      ((m.live q i).2.1.trans_eq len))
  unfold Input.translations
  refine (Finset.sum_le_sum (fun i _ => e i)).trans_eq ?_
  rw [sum_const,card_range,smul_eq_mul]
  rfl

end QIso.WindowRun

