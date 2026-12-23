import Quasigroup.NameSeedBridge

/-! Share one trace between projection and the inner-node counter. Keep the separate cost of the profile comparison, including a negative answer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000
open Follow
variable {V W : Type u} [Add V] [Add W] [Finite V]
    {A : Profile P V} {B : Profile Q W}
    (a : Place A H H') (b : Place B K K') (o : Sheet H K) (inc : H.S ⊆ H'.S)
    (tag : Follow.Ink δ) (request : Request H'.S)
    {k l m : ℕ} (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)
    (lim : Fintype.card α ≤ 2^l) (enf : a.Enforces b request)

structure Product (o : Sheet H K) (H' : Stage M) (K' : Stage N)
    (inc : H.S ⊆ H'.S) (tag : Ink δ) (w : Request H'.S)
    (r n c : ℕ) (ε : ℝ) where
  out : Sheet H' K'
  nodes : ℕ
  names : ℕ
  read : out.data.read.accepts = (o.advance H' K' inc tag w).rule.accepts
  permits : ∀ g, out.permits g ↔ (o.advance H' K' inc tag w).permits g
  limited : nodes ≤ r
  paid : (names:ℝ) ≤ ((n:ℝ)+2) * NameBoard.budget n c ε

def build (enf : a.Enforces b request)
    (d : Decision A B (a.gate b o) m n)
    (cost : ℕ) (price : (cost:ℝ) ≤ ((n:ℝ)+2)*NameBoard.budget n c ε) :
    Product o H' K' inc tag request (3+6*(l*k*Fintype.card α)) n c ε := by
  let u := actual a b o tag request small lim d
  let p := o.advance H' K' inc tag request
  let result := (u.map (a.project b o tag request)).getD .no
  have q : result.Correct (· ∈ (clipped H'.S K'.S p.rule).accepts) :=
    answer_ok a b o inc tag request small lim enf d
  let t := p.repack result q
  have e : t.data.read.accepts = p.rule.accepts := Sweep.Problem.repack_eq _ _ _
  refine ⟨t,((u.map (fun z => Outline.Run.m z)).getD 0),cost,e,?_,bound a b o tag request small lim d,price⟩
  intro g
  change t.permits g ↔ p.permits g
  rw [Sheet.permits,e,Sweep.Problem.permits]
  rfl

end QIso.NameSeed

