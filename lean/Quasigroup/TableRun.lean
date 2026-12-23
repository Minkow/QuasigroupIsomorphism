import Quasigroup.ActualRows
import Quasigroup.LayerResult

/-! Starting the recursion on a given group of independent batch
maps. After projection exactly the permitted table isomorphisms
remain, with the entire stabilizer of a successful comparison. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family.PointAction
open Active Equiv Finset
universe u v w t
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a : ℕ}
    {G H : Type u} [Group G] [Group H] [Finite G] [Finite H] {π : H →* G}
    {K : V.Names → Type u} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    [Subsingleton (K V.zero)] {D : Extension K π} (W : PointAction D)
    {β : Type v} (Q : Table β) {σ : Type w} {τ : Type t} {arity : σ → ℕ}
    (c : Paint α arity τ) (d : Paint β arity τ) (e : α ≃ β)
    {b : V.Names → ℝ} (enough : 3 ≤ a) (cap : stock K ≤ b)

def input : Call V a b G :=
  (W.actions c a).start W.respects (W.initial (Q := Q) c d e a) enough cap

def answer (p : Perm α) := p ∈ W.perm.range ∧ Global P Q c d (p.trans e)

variable (short : ∀ i, arity i ≤ a)
include short

theorem exact (h : H) : (W.input Q c d e enough cap).ok h ↔
    Global P Q c d ((W.perm h).trans e) := by
  rw [← Batches.exact (B := V.batches) enough short]
  exact ⟨fun ok J s t => ok ⟨J,s,t⟩,fun ok J => ok _ J.property.1 J.property.2⟩

theorem remove {n : ℕ} {w : Reply H} (run : (W.input Q c d e enough cap).Run false n w) :
    (w.send W.perm 1).Correct (W.answer Q c d e) := by
  apply run.correct.send
  intro g
  constructor
  · rintro ⟨⟨h,rfl⟩,ok⟩
    exact ⟨h,one_mul _,(W.exact Q c d e enough cap short h).mpr ok⟩
  rintro ⟨h,rfl,ok⟩
  rw [one_mul]
  exact ⟨⟨h,rfl⟩,(W.exact Q c d e enough cap short h).mp ok⟩

include cap in
theorem total :
    ∃ (n : ℕ) (w : Reply H), (W.input Q c d e enough cap).Run false n w ∧
      (w.send W.perm 1).Correct (W.answer Q c d e) ∧ n ≤ 2 + 6*Nat.log2 (size K) := by
  obtain ⟨n,w,run⟩ := (W.input Q c d e enough cap).solve
  exact ⟨n,w,run,W.remove Q c d e enough cap short run,run.count⟩

end QIso.Glue.Family.PointAction
