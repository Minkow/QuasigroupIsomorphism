import Quasigroup.TallyReceipt

/-! The traced driver constructs every child from the measured proposals. Erasing receipts gives precisely the old instruction, including the ordering of its children. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
open Stack
variable (b : Setup α n z s) (t : Terminal P Q) (x : α)
  (schedule : Route n z (initial P x))

def inspect {C : Config P} (h : C.Proper s) (r : Route n z C) (V : View C Q) :
    Instruction (Node P Q n z s) (Answer α) × Receipt α :=
  match r with
  | .done a => (.stop (t.finish a V),finish α)
  | @Route.more _ _ _ _ _ _ _ k e q =>
    let B := request e V
    (Node.branch ((e.paid b h).step.proper h) q (B.release k),B.receipt)

def instrument : Node P Q n z s → Instruction (Node P Q n z s) (Answer α) × Receipt α
  | .root =>
    (.fork (Fintype.card α) (Fintype.card_pos_iff.mpr ⟨x⟩) (fun i =>
       .active (initial_proper P b x) schedule (seed P Q x ((Fintype.equivFin α).symm i)).value),
     (firstBatch P Q x).receipt)
  | .active h r V => inspect b t h r V

theorem erasure : Prod.fst ∘ instrument b t x schedule = Node.program b t x schedule := by
  funext X
  cases X with
  | root => simp only [Function.comp_apply,instrument,Node.program,seed_eq]
  | active _ r _ =>
    cases r with
    | done => rfl
    | more e q =>
      simp only [Function.comp_apply,instrument,Node.program,inspect,Node.proceed,
        Node.after,release e _ b.ambient]

theorem valid_at {X : Node P Q n z s} (seen : Seen (Node.program b t x schedule) .root X) :
    Valid s n z (instrument b t x schedule X).2 := by
  cases X with
  | root =>
    exact valid b (Fits.empty _ (le_refl (0:ℝ))) s.dpos.le _ (first_good P Q x b)
  | active h r V =>
    obtain ⟨l,f,ok⟩ := Node.persistent b t x schedule seen
    cases r with
    | done => exact finishing b
    | more e q =>
      exact valid b f h.bounded _ (good b e V ok (f.total h.bounded).1)

end QIso.Follow.Tally

