import Quasigroup.CyclicCounts
import Quasigroup.CappedOrbit
import Quasigroup.SiftProjection

/-! An assignment records one cyclic increment per generator. No group enumeration is required. The group acting on the position set may be nonabelian. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

abbrev Mark (G : Type u) (n : ℕ) := G × Multiplicative (ZMod n)

def marks (S : List G) (L : List (ZMod n)) : List (Mark G n) :=
  S.zipWith (fun g a => (g,Multiplicative.ofAdd a)) L

abbrev orbit (S : List G) (x : X) := MulAction.orbit (Short.groupOf S) x

theorem start (S : List G) (x : X) : x ∈ orbit S x := ⟨1,one_smul _ x⟩

theorem step {g : G} (h : g ∈ Short.groupOf S) {y : X} (e : y ∈ orbit S x) :
    g • y ∈ orbit S x := by
  obtain ⟨u,rfl⟩ := e
  exact ⟨(⟨g,h⟩ : Short.groupOf S) * u,mul_smul _ _ _⟩

theorem enter {g : G} : orbit S x ⊆ orbit (g::S) x := by
  rintro _ ⟨a,rfl⟩
  have k : Short.groupOf S ≤ Short.groupOf (g::S) := by rw [Short.extend]; exact le_sup_right
  exact ⟨inclusion k a,rfl⟩

omit [NeZero n] in
theorem strip (h : S.length = L.length) :
    (marks S L).map (MonoidHom.fst G (Multiplicative (ZMod n))) = S := by
  induction S generalizing L with
  | nil => cases L <;> rfl
  | cons g S ih =>
    cases L with
    | nil => simp at h
    | cons a L => exact congrArg (g :: ·) (ih (Nat.succ.inj h))

omit [NeZero n] in
theorem projection (h : S.length = L.length) :
    (Short.groupOf (marks S L)).map (MonoidHom.fst G (Multiplicative (ZMod n))) =
      Short.groupOf S := by
  rw [←Sims.project,strip h]

omit [NeZero n] in
theorem moves (h : S.length = L.length) {p : Mark G n} (e : p ∈ Short.groupOf (marks S L)) :
    p.1 ∈ Short.groupOf S :=
  (projection h) ▸ (show p.1 ∈ (Short.groupOf (marks S L)).map
    (MonoidHom.fst G (Multiplicative (ZMod n))) from ⟨p,e,rfl⟩)

def Compatible (x : X) (S : List G) (L : List (ZMod n)) (f : X → ZMod n) :=
  ∀ p ∈ marks S L, ∀ y ∈ orbit S x, f (p.1 • y) = p.2.toAdd + f y

def Fits (x : X) (S : List G) (L : List (ZMod n)) : Prop :=
  S.length = L.length ∧ ∃ f, Compatible x S L f

end QIso.PhaseScan

