import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Logic.Relation

/-!
# Pair consistency for a fixed base map (§7)

The domains may depend on the vertex. Several constraints on the same
ordered pair are combined by intersection. Only functionality of the
result on edges is required. No commutativity or simultaneous choice
of paths is used.
-/
set_option autoImplicit false
noncomputable section
open Relation
namespace QIso.Consistency
universe u v w
variable {I : Type u} {C : I → Type v}

abbrev Pairs (C : I → Type v) := ∀ x y : I, C x → C y → Prop
def refinePairs (R : Pairs C) : Pairs C :=
  fun x y a b => R x y a b ∧ ∀ z, ∃ c, R x z a c ∧ R z y c b

def stage (R : Pairs C) : ℕ → Pairs C
  | 0 => R
  | n+1 => refinePairs (stage R n)

def Satisfies (R : Pairs C) (s : ∀ x, C x) := ∀ x y, R x y (s x) (s y)

theorem survives {R : Pairs C} {s : ∀ x, C x} (ok : Satisfies R s) (n : ℕ) :
    Satisfies (stage R n) s := by
  induction n with
  | zero => exact ok
  | succ n ih => exact fun x y => ⟨ih x y, fun z => ⟨s z, ih x z, ih z y⟩⟩

theorem stage_le (R : Pairs C) (n : ℕ) : stage R n ≤ R := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact fun x y a b h => ih x y a b h.1

theorem stabilizes [Finite I] [∀ x, Finite (C x)] (R : Pairs C) :
    ∃ n, stage R (n+1) = stage R n := by
  obtain ⟨S, ⟨n, rfl⟩, minimal⟩ := (Set.toFinite (Set.range (stage R))).exists_minimal
    (Set.range_nonempty _)
  have le : stage R (n+1) ≤ stage R n := fun _ _ _ _ h => h.1
  exact ⟨n, le_antisymm le (minimal ⟨n+1, rfl⟩ le)⟩

structure Network (R : Pairs C) where
  edge : I → I → Prop
  symm : Symmetric edge
  diagonal : ∀ x a b, R x x a b → a = b
  determined : ∀ x y, edge x y → ∀ a b c, R x y a b → R x y a c → b = c
  free : ∀ x y, x ≠ y → ¬edge x y → ∀ a b, R x y a b

namespace Network
variable {R : Pairs C} (N : Network R)

def connected : Setoid I where
  r := ReflTransGen N.edge
  iseqv := ⟨fun _ => .refl, fun h => ReflTransGen.symmetric N.symm h, fun h k => h.trans k⟩

def root (x : I) := (Quotient.mk N.connected x).out

theorem path (x : I) : ReflTransGen N.edge (N.root x) x :=
  Quotient.exact (Quotient.out_eq (Quotient.mk N.connected x))

theorem root_eq {x y : I} (e : N.edge x y) : N.root x = N.root y := by
  have h : Quotient.mk N.connected x = Quotient.mk N.connected y :=
    Quotient.sound (show ReflTransGen N.edge x y from .single e)
  exact congrArg Quotient.out h

theorem path_unique {S : Pairs C} (sub : S ≤ R) (stable : refinePairs S = S)
    {x y : I} (path : ReflTransGen N.edge x y) (a : C x) :
    ∀ b c, S x y a b → S x y a c → b = c := by
  induction path with
  | refl =>
    intro b c hb hc
    exact (N.diagonal _ _ _ (sub _ _ _ _ hb)).symm.trans (N.diagonal _ _ _ (sub _ _ _ _ hc))
  | @tail y z prev e ih =>
    intro b c hb hc
    have b' : refinePairs S x z a b := by rwa [stable]
    have c' : refinePairs S x z a c := by rwa [stable]
    obtain ⟨u, hu, ub⟩ := b'.2 y
    obtain ⟨v, hv, vc⟩ := c'.2 y
    obtain rfl := ih u v hu hv
    exact N.determined y z e u b c (sub _ _ _ _ ub) (sub _ _ _ _ vc)

include N in
/-- One diagonal witness per component suffices. Rechecking the edge
using an arbitrary intermediate vertex enforces every cycle. -/
theorem assemble {S : Pairs C} (sub : S ≤ R) (stable : refinePairs S = S)
    (diags : ∀ x, ∃ a, S x x a a) : ∃ s, Satisfies R s := by
  choose a diag using diags
  have reach : ∀ x y, ∃ b, S x y (a x) b := by
    intro x y
    have h : refinePairs S x x (a x) (a x) := by rw [stable]; exact diag x
    obtain ⟨b, hb, _⟩ := h.2 y
    exact ⟨b, hb⟩
  choose b hb using reach
  let s := fun x => b (N.root x) x
  have along (x y : I) (same : N.root x = N.root y) : S x y (s x) (s y) := by
    have h : refinePairs S (N.root x) y (a (N.root x)) (b (N.root x) y) := by
      rw [stable]
      exact hb _ _
    obtain ⟨c, hc, cy⟩ := h.2 x
    have eq := N.path_unique sub stable (N.path x) _ _ _ hc (hb _ _)
    unfold s
    rw [← same]
    rwa [eq] at cy
  refine ⟨s, fun x y => ?_⟩
  by_cases eq : x = y
  · subst y
    exact sub _ _ _ _ (along x x rfl)
  by_cases e : N.edge x y
  · exact sub _ _ _ _ (along x y (N.root_eq e))
  · exact N.free x y eq e _ _

include N in
theorem solved (n : ℕ) (stable : stage R (n+1) = stage R n) :
    (∃ s, Satisfies R s) ↔ ∀ x, ∃ a, stage R n x x a a := by
  constructor
  · rintro ⟨s, hs⟩ x
    exact ⟨s x, survives hs n x x⟩
  · exact N.assemble (stage_le R n) stable

end Network

section UnknownBase
variable {A : Type v} {R S U : Pairs (fun _ : I => A)}

/-- Composition of row maps survives a simultaneous refinement round.
The witness at z in the second relation is taken at the image of z. -/
theorem compose (f : I → I) (mul : A → A → A)
    (law : ∀ x y a b c d, R x y a b → S (f x) (f y) c d → U x y (mul c a) (mul d b))
    {x y : I} {a b c d : A} (hr : refinePairs R x y a b)
    (hs : refinePairs S (f x) (f y) c d) :
    refinePairs U x y (mul c a) (mul d b) := by
  refine ⟨law _ _ _ _ _ _ hr.1 hs.1, fun z => ?_⟩
  obtain ⟨e, he, eh⟩ := hr.2 z
  obtain ⟨g, hg, gh⟩ := hs.2 (f z)
  exact ⟨mul g e, law _ _ _ _ _ _ he hg, law _ _ _ _ _ _ eh gh⟩

theorem invert (f : I ≃ I) (inv : A → A)
    (law : ∀ x y a b, R x y a b → S (f x) (f y) (inv a) (inv b))
    {x y : I} {a b : A} (hr : refinePairs R x y a b) :
    refinePairs S (f x) (f y) (inv a) (inv b) := by
  refine ⟨law _ _ _ _ hr.1, fun z => ?_⟩
  obtain ⟨w, rfl⟩ := f.surjective z
  obtain ⟨c, hc, ch⟩ := hr.2 w
  exact ⟨inv c, law _ _ _ _ hc, law _ _ _ _ ch⟩

end UnknownBase
end QIso.Consistency
