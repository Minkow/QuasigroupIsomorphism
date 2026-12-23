import Quasigroup.RealizeRun
import Quasigroup.RunBound

/-! The group-theoretic recursion has a checked full return and an
explicit call bound. Arithmetic cost of computing the projections
is separate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a : ℕ} {b : V.Names → ℝ}

namespace Call
variable (C : Call V a b O)

theorem total :
    ∃ n w, C.Run false n w ∧ w.Correct C.ok ∧ n ≤ 2 + 6 * Nat.log2 C.activeSize := by
  obtain ⟨n,w,t⟩ := C.solve
  exact ⟨n,w,t,t.correct,t.count⟩

theorem negative : (∃ n, C.Run false n .no) ↔ ¬∃ g, C.ok g := by
  constructor
  · exact fun ⟨_,h⟩ => Reply.rejected.mp h.correct
  intro h
  obtain ⟨n,w,t⟩ := C.solve
  cases w with
  | no => exact ⟨n,t⟩
  | yes r S => exact (h ⟨r,Reply.contains t.correct⟩).elim

variable {C} {r : C.H} {S : Set C.H} {n : ℕ} {p : Bool}

theorem Run.source (run : C.Run p n (.yes r S)) :
    Subgroup.closure S = C.B.source := by
  have h := run.correct
  have t := C.B.translate (Reply.contains h)
  ext x
  have eq := (h (r*x)).symm.trans (t (r*x))
  simpa only [Reply.denotes,coset,Set.mem_setOf_eq,inv_mul_cancel_left] using eq

theorem Run.fine_base {s : C.Split} {y : s.Q} {T : Set s.Q}
    (run : s.top.Run true n (.yes y T)) :
    (Subgroup.closure T).comap s.q = s.L.preimage C.B :=
  congrArg (Subgroup.comap s.q) run.source

end Call

namespace Actions
variable {K : V.Names → Type u} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    [Subsingleton (K V.zero)] {A : V.Groups a K} (actions : Actions A)
    {G H : Type u} [Group G] [Group H] [Finite G] [Finite H] {π : H →* G}
    {D : Extension K π} {B : Extension.Tests π (V.Strip a)}

def start (actions : Actions A) (motion : D.Respects) (localRows : Local D B A)
    (enough : 3 ≤ a) (cap : stock K ≤ b) : Call V a b G where
  K := K
  A := A
  keep := actions.forcing
  G := G
  H := H
  σ := MonoidHom.id _
  proj := π
  D := D
  B := B
  moves := motion
  localRows := localRows
  bound := by
    haveI : Subsingleton (MonoidHom.id G).ker :=
      ⟨fun x y => Subtype.ext ((show x.val = 1 from x.property).trans
        (show y.val = 1 from y.property).symm)⟩
    exact Funded.begin cap
  enough := enough

end Actions
end QIso.Glue.Family
