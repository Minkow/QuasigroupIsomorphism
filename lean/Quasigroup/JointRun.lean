import Quasigroup.InitialBudget
import Quasigroup.BatchComparison

/-! A checked reduction from the table problem with a prescribed old
action to the two leaf tasks. The projection to points is included. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Equiv Active Finset
universe u v w t
variable {α G : Type u} [Group G] {P : Table α} {V : Family P}
    {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}

namespace Base
variable (U : Base V G)

variable (c : Paint α arity τ)

variable [Fintype α] {k n : ℕ}

variable {l a : ℕ} (small : ∀ x, Small P ↑V.H.S V.E (2^k*V.H.S.card) x)

variable [Finite G] (Q : Table β) (d : Paint β arity τ) (e : α ≃ β)
    (limit : Fintype.card α ≤ 2^l) (enough : 3 ≤ a)

def entry (small : ∀ x, Small P ↑V.H.S V.E (2^k*V.H.S.card) x)
    (limit : Fintype.card α ≤ 2^l) (enough : 3 ≤ a) (p : Perm α) :
    Call V a (fun _ => (k : ℝ)*l) G :=
  (U.action c).input Q c d (p.trans e) enough (U.cap c small limit)

inductive Derive (small : ∀ x, Small P ↑V.H.S V.E (2^k*V.H.S.card) x)
    (limit : Fintype.card α ≤ 2^l) (enough : 3 ≤ a) : ℕ → Reply (Perm α) → Prop
  | unavailable (fail : ¬∃ g, U.feasible c Q d e g) : Derive small limit enough 1 .no
  | run {g : G} {p : Perm α} (ok : U.comparisons Q c d e g p)
      {n : ℕ} {w : Reply (U.single c)}
      (sub : (U.entry c Q d e small limit enough p).Run false n w) :
      Derive small limit enough (n+1)
        ((w.send (U.point c) 1).send (MonoidHom.id _) p)

theorem derive : ∃ n w, U.Derive c Q d e small limit enough n w := by
  by_cases h : ∃ g, U.feasible c Q d e g
  · obtain ⟨g,hg⟩ := h
    obtain ⟨p,hp⟩ := (U.independent Q c d e g).mpr hg
    obtain ⟨n,w,t⟩ := (U.entry c Q d e small limit enough p).solve
    exact ⟨_,_,.run hp t⟩
  exact ⟨_,_,.unavailable h⟩

variable {U c Q d e small limit enough} {m : ℕ} {w : Reply (Perm α)}
    (sub : U.Derive c Q d e small limit enough m w)
include sub

theorem Derive.correct (short : ∀ i, arity i ≤ a) : w.Correct (U.allowed c Q d e) := by
  cases sub with
  | unavailable fail =>
    exact Reply.rejected.mpr (fun ⟨_,t⟩ => fail t.necessity)
  | @run g p valid _ r h =>
    have exact := (U.action c).remove Q c d (p.trans e) enough (U.cap c small limit) short h
    exact exact.send (MonoidHom.id _) p (covers valid)

theorem Derive.count : m ≤ 3 + 6*(l*k*Fintype.card α) := by
  cases sub with
  | unavailable => omega
  | @run g p valid n r h =>
    have b : n ≤ 2 + 6*Nat.log2 (size (U.factors c)) := h.count
    have z := U.product_size c small limit
    omega

end Base
end QIso.Glue.Family
