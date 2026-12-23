import Quasigroup.PrimePlan
import Quasigroup.LayerData

/-! Supply the actual translation step from a prime-field procedure
for the live subgroup. The degree bound refers to the current board. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue Adic
universe u
variable {G : Type u} [Group G] [Finite G] {H N : Subgroup G}
    {I A : Type u} [Finite I] [AddCommGroup A] [Finite A]
    {K : Type} [Fintype K] {m : K → ℕ} [∀ k, NeZero (m k)] {Z : Type}
    {P : Action G I A (ZMod (∏ k, m k))} {c b : Pattern I (ZMod (∏ k, m k)) Z}
    {cop : Pairwise fun i j => (m i).Coprime (m j)}
    {a d M e : ℕ} {member : G → List G → Bool}
    (pol : Policy G a d M) (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

namespace Action.CoarseAnswer
variable {u : G} {S : List G} (h : P.CoarseAnswer (CRT.read m cop) b c u S)
    (size : Nat.card A ≤ 2^a) (small : Nat.card I ≤ M) (r : PrimePowers m d)

def scheduled : Gluing.Calls.Result (h.live.System b.times (P.target b c u) (CRT.read m cop))
    (∑ k, r.e k) := by
  letI := r.prime
  have reduced : Nat.card b.Open ≤ M :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans small
  let plan := fun k => prepare pol ok S reduced (h.piece k).perm (r.p k)
  let z := h.runAll size (PrimePowers.f (m := m)) PrimePowers.onto r.kill
    (T := fun k => (plan k).tests) (fun k => (plan k).valid) (fun k => (plan k).solve)
    Finset.univ.toList (fun _ => by simp) ok
  exact z.recount (Finset.sum_map_toList ..)

theorem budget : (scheduled pol ok h size small r).calls ≤ Fintype.card K * Nat.log 2 d :=
  (scheduled pol ok h size small r).upper.trans r.sum

end Action.CoarseAnswer

def planFor (size : Nat.card A ≤ 2^a) (small : Nat.card I ≤ M)
    (r : PrimePowers m d) : P.Solver (CRT.read m cop) b c := by
  intro y U h
  let s := Action.CoarseAnswer.scheduled pol ok h size small r
  exact ⟨s.state,s.correct⟩

open NormalSection
namespace Board.LayerData

variable (x : LayerData H N e)

def supply (r : PrimePowers x.m d) (room : Nat.card G ≤ 2^a)
    (b : Board G) (fix : b.Fixed H) (limit : b.degree ≤ M) :
    (x.eliminate member ok b fix).need := by
  letI := x.den
  letI := x.num
  letI := x.orders
  letI : ∀ i, NeZero (x.m i) := fun i => ⟨(x.positive i).ne'⟩
  letI := x.abelian.comm
  letI := x.abelian.module
  letI := translate H N (X := b.X) fix
  have sz : Nat.card (Additive (Q H N)) ≤ 2^a :=
    (Nat.card_le_card_of_surjective _ (NormalSection.onto H N)).trans
      ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans room)
  have pos : Nat.card (Row (Additive (Q H N)) b.X (ZMod (∏ i, x.m i))) ≤ M :=
    (Row.total ..).le.trans limit
  intro u U h
  exact planFor (P := (x.abelian.normalize (X := b.X) fix).rows _) (cop := x.coprime)
    (b := pattern (Additive (Q H N)) (b.code _) b.left)
    (c := pattern (Additive (Q H N)) (b.code _) b.right) pol ok sz pos r h

end Board.LayerData
end QIso.Shifts
