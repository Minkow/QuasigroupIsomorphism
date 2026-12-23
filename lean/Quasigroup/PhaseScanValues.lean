import Quasigroup.PhaseScanStays

/-! Store one decorated representative per reachable point. All choices give identical increments when every stabilizer word has zero phase. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

attribute [local instance] move
variable [DecidableEq X] [Fintype X]

omit [NeZero n] [DecidableEq X] [Fintype X] in
theorem reach (e : S.length = L.length) {y : X} (hy : y ∈ orbit S x) :
    ∃ p ∈ groupOf (marks S L), p.1 • x = y := by
  obtain ⟨g,rfl⟩ := hy
  have m := (projection e).ge g.property
  obtain ⟨p,hp,hg⟩ := m
  change p.1 = g.val at hg
  exact ⟨p,hp,congrArg (· • x) hg⟩

def read (T : List (Mark G n)) (x y : X) : ZMod n :=
  (((T.find? (fun p => decide (p.1 • x = y))).map fun p => p.2.toAdd)).getD 0

def values (x : X) (S : List G) (L : List (ZMod n)) : X → ZMod n :=
  read (Position.reps (marks S L) x) x

omit [NeZero n] in
theorem Stays.value (h : Stays x S L) {p : Mark G n} (hp : p ∈ groupOf (marks S L)) :
    values x S L (p.1 • x) = p.2.toAdd := by
  obtain ⟨t,ht⟩ := Position.covers (marks S L) (y := x) hp
  obtain ⟨m,a⟩ := Position.found (marks S L) ht
  have v := h (t⁻¹*p) ((groupOf _).mul_mem ((groupOf _).inv_mem m) hp)
  change t.1 • x = p.1 • x at a
  have q : t.2⁻¹*p.2 = 1 := v (by
    change (t.1⁻¹*p.1) • x = x
    rw [mul_smul,←a,inv_smul_smul])
  change ((Position.locate (marks S L) x (p • x)).map fun g => g.2.toAdd).getD 0 = p.2.toAdd
  rw [ht,←inv_mul_eq_one.mp q]
  rfl

end QIso.PhaseScan

