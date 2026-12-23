import Quasigroup.SmallMoveMachine

/-! Freeze a membership table for every primitive block before testing the first coset. The new machine agrees with the original one even without hypotheses on the inputs. -/
set_option autoImplicit false
namespace QIso.FlagScan
open SmallMove
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
  Short Cut
universe u v w t
variable {W : Type v} [Group W] {I : Type t} {p d l c : ℕ} [Fact p.Prime]
    (F : Family.{u,v,t} W I p)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

variable {G : Type v} [Group G] {X : Type w} {Y : Type*}
    [MulAction W X] [MulAction G Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    [DecidableEq (Equiv.Perm I)] [∀ i, DecidableEq (F.Q i).X]
    [∀ i, DecidableEq (F.Q i).Marginal]
    (U : List X) (V : List Y) (m : ℕ) (S : List G) (π : G →* W)
    (h : ∀ i w, F.act w i = i ↔ w ∈ F.stab i) (order : List I)


variable (dim : I → ℕ) (vec : ∀ i, Fin (dim i) → (F.Q i).X)
    (A : ∀ i, List (F.Q i).Marginal)

abbrev Readers := List (Σ i, Sims.Reader (F.Q i).Marginal (F.Q i).X)

@[noinline] def prepare (l : ℕ) : Readers F :=
  order.map fun i =>
    ⟨i,Sims.prepare (List.ofFn (vec i)) (p^dim i) (isolate p l (vec i) (A i))⟩

def matchesAll (T : Readers F) : W → Bool :=
  wrap F.act (T.map fun z => fun w =>
    z.2.test (((F.action z.1).comp (inclusion (F.inside z.1))) w))

omit [DecidableEq I] in
theorem agrees (l : ℕ) :
    matchesAll F (prepare F order dim vec A l) = gate F order dim vec A l := by
  simp only [matchesAll,prepare,gate,locker,List.map_map,Function.comp_def]

def cachedMachine (d l q : ℕ) :=
  let B := (shortKeys V m S).map π
  let T := prepare F order dim vec (acquire F U m B h d) l
  pull V m S π U (matchesAll F T) (cap p d l) q

theorem cached_eq (d l q : ℕ) :
    cachedMachine F U V m S π h order dim vec d l q =
      machine F U V m S π h order dim vec d l q := by
  simp only [cachedMachine,agrees,machine]
end QIso.FlagScan

