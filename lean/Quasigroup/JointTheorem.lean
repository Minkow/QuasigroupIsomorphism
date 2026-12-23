import Quasigroup.JointRun

/-! The table form of the joint extension step. The solution coset
is stated on actual points, with arbitrary auxiliary coordinates
eliminated. The bounds count candidates per row and recursion nodes. -/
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

def original : Subgroup (Perm α) :=
  (U.ambient.map (MonoidHom.snd G (Perm α))) ⊓ Global.aut P c

omit [Fintype α] [Finite G] in
theorem original_iff (p : Perm α) :
    p ∈ U.original c ↔ (∃ g, U.Compatible g p) ∧ Global P P c c p := by
  constructor
  · rintro ⟨⟨⟨g,q⟩,h,m⟩,t⟩
    change q = p at m
    subst q
    exact ⟨⟨g,h⟩,t⟩
  rintro ⟨⟨g,h⟩,t⟩
  exact ⟨⟨(g,p),h,rfl⟩,t⟩

variable (short : ∀ i, arity i ≤ a)
include short

theorem rejected :
    (∃ m, U.Derive c Q d e small limit enough m .no) ↔ ¬∃ p, U.allowed c Q d e p := by
  constructor
  · exact fun ⟨_,h⟩ => Reply.rejected.mp (h.correct short)
  intro h
  obtain ⟨n,w,t⟩ := U.derive c small Q d e limit enough
  cases w with
  | no => exact ⟨n,t⟩
  | yes r S => exact (h ⟨r,Reply.contains (t.correct short)⟩).elim

theorem joint {D : Set α} (generated : P.gen D = Set.univ)
    (starts : ∀ x ∈ D, Small P ↑V.H.S V.E (2^k*V.H.S.card) x) :
    (∃ x y, Escape P ↑V.H.S V.E (2^k*V.H.S.card) x y ∧
      x ∉ V.H.S ∧ y ∉ V.H.S ∧ ¬V.E x y) ∨
    (∃ (s : ∀ x, Small P ↑V.H.S V.E (2^k*V.H.S.card) x) (m : ℕ) (w : Reply (Perm α)),
      U.Derive c Q d e s limit enough m w ∧ w.Correct (U.allowed c Q d e) ∧
      m ≤ 3 + 6*(l*k*Fintype.card α) ∧
      ∀ J : V.Strip a, Nat.card (Tuple (U.factors c) J.val) ≤ (2^l)^(k*a)) := by
  rcases V.uniform.dichotomy V.root generated starts with ⟨x,y,h⟩|s
  · exact Or.inl ⟨x,y,h,h.outside V.root⟩
  obtain ⟨m,w,t⟩ := U.derive c s Q d e limit enough
  exact Or.inr ⟨s,m,w,t,t.correct short,t.count, U.row_bound c s limit⟩

variable {U c Q d e small limit enough} {r : Perm α} {S : Set (Perm α)} {m : ℕ}

theorem Derive.source (sub : U.Derive c Q d e small limit enough m (.yes r S)) :
    Subgroup.closure S = U.original c := by
  have h := sub.correct short
  obtain ⟨⟨g,hg⟩,b⟩ := Reply.contains h
  ext x
  have eq : U.allowed c Q d e (r*x) ↔ x ∈ Subgroup.closure S := by
    simpa only [Reply.denotes,coset,Set.mem_setOf_eq,inv_mul_cancel_left] using h (r*x)
  rw [← eq,U.original_iff]
  constructor
  · rintro ⟨⟨f,hf⟩,a⟩
    have cc := hg.inv.mul hf
    rw [inv_mul_cancel_left] at cc
    have t := a.trans b.symm
    have z : ((r*x).trans e).trans (r.trans e).symm = x := by ext; simp
    rw [z] at t
    exact ⟨⟨_,cc⟩,t⟩
  rintro ⟨⟨f,hf⟩,a⟩
  exact ⟨⟨_,hg.mul hf⟩,a.trans b⟩

end Base
end QIso.Glue.Family
