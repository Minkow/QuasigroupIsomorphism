import Quasigroup.SharedComplete

/-! Finite questions and short answer lists for each target table. Queries are known before any matrix assignment. Only the soundness specification mentions a genuine move. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}

structure Pool (J : Type v) (A : Type w) (B : Type i) where
  asks : Finset A
  offer : J → A → Finset B

variable {P Q : Pool J A B}

def Good (D : J → Ω → Prop) (eval : Ω → A → B) (k : ℕ) (P : Pool J A B) :=
  ∀ j x, x ∈ P.asks →
    (P.offer j x).card ≤ 2^k ∧ ∀ e, D j e → eval e x ∈ P.offer j x

def Agrees (P : Pool J A B) (a b : A → B) := ∀ x ∈ P.asks, a x = b x

theorem Good.narrow (h : Good D eval k P) {x : A} (m : x ∈ P.asks) :
    Shared.Narrow D k (fun e => eval e x) :=
  fun j => ⟨P.offer j x,h j x m⟩

theorem Good.weaken (h : Good D eval k P) (l : k ≤ r) : Good D eval r P :=
  fun j x m => ⟨(h j x m).1.trans (Nat.pow_le_pow_right (by decide) l),(h j x m).2⟩

def empty (J : Type v) (A : Type w) (B : Type i) : Pool J A B := ⟨∅,fun _ _ => ∅⟩

theorem empty_good : Good D eval k (empty _ _ _) :=
  fun _ _ h => (notMem_empty _ h).elim

def append (P Q : Pool J A B) : Pool J A B where
  asks := P.asks ∪ Q.asks
  offer y x := if x ∈ P.asks then P.offer y x else Q.offer y x

theorem together (v : Good D eval k P) (w : Good D eval k Q) :
    Good D eval k (append P Q) := by
  intro j x m
  simp only [append] at m ⊢
  split
  · exact v _ _ (by assumption)
  next h => exact w _ _ ((mem_union.mp m).resolve_left h)

theorem both {u v : A → B} :
    Agrees (append P Q) u v ↔ Agrees P u v ∧ Agrees Q u v := by
  simp only [Agrees,append,mem_union,or_imp,forall_and]

theorem length (P Q : Pool J A B) :
    (append P Q).asks.card ≤ P.asks.card + Q.asks.card := card_union_le _ _

end QIso.Catalog

