import Quasigroup.CappedOrbit

/-! It suffices to list the union of the small source orbits. We never
enumerate target orbits, even for a rejection. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

variable [DecidableEq X] (S : List G) (L : ℕ) (A : List X)

def positions := A.flatMap (points S L)

def Stable (S : List G) (D : List X) := ∀ g ∈ groupOf S, ∀ y ∈ D, g • y ∈ D

def pivot := A.find? (large S L)

variable (miss : pivot S L A = none)
include miss

theorem bounded (x : X) (m : x ∈ A) : large S L x = false :=
  Bool.eq_false_iff.mpr (List.find?_eq_none.mp miss x m)

theorem domain_bound : (positions S L A).length ≤ A.length * L := by
  have h := bounded S L A miss
  clear miss
  induction A with
  | nil => simp [positions]
  | cons x A ih =>
    have a := h x (.head _)
    simp only [large,decide_eq_false_iff_not,not_lt] at a
    rw [positions,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
      Nat.add_comm (A.length * L)]
    exact Nat.add_le_add a (ih (fun y m => h y (.tail _ m)))

theorem enumerated (z : X) :
    z ∈ positions S L A ↔ ∃ x ∈ A, z ∈ MulAction.orbit (groupOf S) x := by
  rw [positions,List.mem_flatMap]
  exact exists_congr fun x => and_congr_right fun m =>
    ⟨reached S L x,all_reached S L x (bounded S L A miss x m)⟩

theorem covered (z : X) (h : z ∈ A) : z ∈ positions S L A :=
  (enumerated S L A miss _).mpr ⟨z,h,1,one_smul _ _⟩

theorem stable : Stable S (positions S L A) := by
  intro g hg z hz
  obtain ⟨x,hx,a,rfl⟩ := (enumerated S L A miss z).mp hz
  exact (enumerated S L A miss _).mpr ⟨x,hx,⟨g,hg⟩*a,mul_smul _ _ _⟩

omit miss
variable (r : G) (B : List X)

def mark (B : List X) (z : X) := decide (z ∈ B)

def Color (S : List G) (D : List X) (c d : X → Bool) (g : G) :=
  g ∈ groupOf S ∧ ∀ x ∈ D, c x = d (g • x)

theorem indicator (equal : A.toFinset.card = B.toFinset.card)
    (D : List X) (contains : ∀ z ∈ A, z ∈ D) (g : G) :
    Color S D (mark A) (fun x => mark B (r • x)) g ↔
    g ∈ groupOf S ∧ Maps A.toFinset B.toFinset (r*g) := by
  refine and_congr_right fun _ => ?_
  simp only [mark,decide_eq_decide]
  constructor
  · intro h
    apply onto _ _ equal
    intro x m
    rw [List.mem_toFinset] at m
    rw [List.mem_toFinset,mul_smul]
    exact (h _ (contains _ m)).mp m
  intro h x _
  simpa only [List.mem_toFinset,mul_smul] using h x

end QIso.Records
