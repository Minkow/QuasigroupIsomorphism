import Quasigroup.SlotProduct
import Quasigroup.CrossSmall

/-! Slot tests follow from group maps and size bounds. The
witness supplies no assertion about the action on the slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active.Slots
open Gluing
universe u v w t s
variable {I : Type u} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {S : Slots N p} {i : I}
    {H : Type v} [Group H] {f : H →* B}

local notation "End" => AddMonoid.End

open Planes.PlanarSL

def orient (e : Bool) (T : Fin 3 → H) (j : Fin 3) := if e then (T j)⁻¹ else T j

inductive Model (S : Slots N p) (i : I) (g h k : B) : Prop
  | same {H W K : Type v} [Group H] [Group W] [Field K] [CharP K p]
      {J : Type} [Fintype J] [DecidableEq J] {a b c : J} {d q : ℕ}
      {f : H →* B} {π₀ : H →* W} (F : (Fin 3 → SL K J) →* W)
      (T : Fin 3 → H) (inv : Bool)
      (stay : S.Stays i f) (sur : Function.Surjective π₀) (pg : IsPGroup p π₀.ker)
      (x : a ≠ b) (y : c ≠ a) (z : c ≠ b)
      (order : Nat.card (E i) = p^d) (bound : 2*d < Fintype.card J ^ 3)
      (comm : ∀ j l, Commute (T j) (T l)) (cop : q.Coprime p)
      (per : ∀ j, T j ^ q = 1) (pos : ∀ j, π₀ (T j) = F (letters K p a j))
      (r : g = f (orient inv T 0)) (s : h = f (orient inv T 1)) (t : k = f (orient inv T 2))
  | other {H W K : Type v} [Group H] [Finite H] [Group W] [Field K]
      {J : Type} [Fintype J] [DecidableEq J] {l d q : ℕ} [Fact l.Prime] [CharP K l]
      {f : H →* B} {π₀ : H →* W} (F : Matrix.SpecialLinearGroup J K →* W)
      (x y z : H) (stay : S.Stays i f)
      (sur : Function.Surjective π₀) (pg : IsPGroup l π₀.ker)
      (gen : Cross.GeneratesNormally F) (ne : p ≠ l) (room : 3 ≤ Fintype.card J)
      (order : Nat.card (E i) = p^d)
      (bound : (d*p.log2.succ)^8 < 2^(Fintype.card J - 2))
      (avoid : l.Coprime q) (period : x^q = 1)
      (r : g = f x) (s : h = f y) (t : k = f z)

theorem Model.test [DecidableEq I] [Finite (E i)] {g h k : G}
    (d : S.Model i (π g) (π h) (π k)) : S.test g h k i := by
  cases d with
  | same F T inv stay sur pg x y z order bound comm cop per pos r s t =>
    apply stay.triple_test r s t
    have e := fixed_small x y z bound F sur pg comm cop per pos order stay.localRep
    cases inv
    · exact e.1
    exact e.2
  | other F x y z stay sur pg gen ne room order bound avoid per r s t =>
    exact stay.test_of_first r s t
      (Cross.fixed_index gen room _ sur pg Fact.out ne order bound stay.localRep avoid per)

end QIso.Glue.Active.Slots
