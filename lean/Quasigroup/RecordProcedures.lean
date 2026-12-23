import Quasigroup.RecordDomain

/-! Two inputs to the reduction. Individual transports are needed
only in large branches. Color transport is needed only on invariant
lists of bounded length. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

structure Procedures (G : Type u) (X : Type v) where
  compare : G → List G → X → X → State G
  colors : List G → List X → (X → Bool) → (X → Bool) → State G

structure Exact (T : Procedures G X) (capacity : ℕ) : Prop where
  compare : ∀ r S x y, (reply (T.compare r S x y)).Correct (point r S x y).accepts
  colors : ∀ S (D : List X), Stable S D → D.length ≤ capacity →
    ∀ c d, (reply (T.colors S D c d)).Correct (Color S D c d)

def shift (a : G) (s : State G) : State G := s.map (fun t => (a*t.1,t.2))

theorem shift_eq (a : G) (s : State G) (g : G) :
    (reply (shift a s)).denotes g ↔ (reply s).denotes (a⁻¹*g) := by
  match s with
  | none => exact Iff.rfl
  | some (t,U) =>
    change (a*t)⁻¹*g ∈ groupOf U ↔ t⁻¹*(a⁻¹*g) ∈ groupOf U
    rw [mul_inv_rev,mul_assoc]

variable [DecidableEq X] (T : Procedures G X) (A B : List X) (L : ℕ) (r : G) (S : List G)

def terminal := shift r
  (T.colors S (positions S L A) (mark A) (fun x => mark B (r • x)))

theorem small_case (valid : Exact T (A.length*L)) (equal : A.toFinset.card = B.toFinset.card)
    (miss : pivot S L A = none) :
    (reply (terminal T A B L r S)).Correct (goal r S A.toFinset B.toFinset).accepts := by
  intro g
  rw [terminal,shift_eq,←valid.colors _ _ (stable S L A miss) (domain_bound S L A miss),
    indicator S A r B equal _ (covered S L A miss),mul_inv_cancel_left]
  exact Iff.rfl

theorem pinned {x y : X} {s : G} {U : List G}
    (h : (reply (some (s,U))).Correct (point r S x y).accepts) :
    (∀ g, (goal s U A.toFinset B.toFinset).accepts g ↔
      (point r S x y).accepts g ∧ Maps A.toFinset B.toFinset g) ∧
      Nat.card (groupOf U) * Nat.card (MulAction.orbit (groupOf S) x) = Nat.card (groupOf S) := by
  have t : (point r S x y).Matches (some (s,U)) := (matches_iff _ _).mpr h
  refine ⟨fun g => and_congr_left (fun _ => (h g).symm),?_⟩
  rw [t.2]
  exact orbit_order r S x

end QIso.Records
