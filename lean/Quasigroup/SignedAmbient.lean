import Quasigroup.SignedUnits

/-! Separate the group membership requirements for the Levi moves and
for the motions with parameter support outside the reserved six indices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

def Realizes (G : Type w) [Group G] [DistribMulAction G (V I K)] (u : A I K) :=
  ∃ g : G, acts (V I K) g = u

omit [Fintype I] [DecidableEq I] in
theorem Realizes.mul {u v : A I K} (a : Realizes G u) (b : Realizes G v) :
    Realizes G (u*v) := by
  obtain ⟨g,rfl⟩ := a
  obtain ⟨h,rfl⟩ := b
  exact ⟨g*h,map_mul _ _ _⟩

def Levi (s : Shape K) (I : Type v) [DecidableEq I] [Fintype I]
    (G : Type w) [Group G] [DistribMulAction G (V I K)] :=
  ∀ d : Side, ∀ i j : I, i ≠ j → ∀ x : K, Realizes G (step s d i j x)

theorem levi_iff (s : Shape K) :
    Levi s I G ↔ ∀ i j : I, i ≠ j → ∀ x : K, Realizes G (parallel s i j x) := by
  constructor
  · intro h i j ne x
    rw [←step_pos]
    exact h pos i j ne x
  intro h d i j ne x
  cases d
  · rw [step_pos]
    exact h _ _ ne x
  rw [step_neg]
  exact h _ _ ne.symm _

theorem has_levi (B : Frame (I := I) s G) : Levi s I G :=
  (levi_iff _).mpr (fun _ _ ne x => ⟨B.levi (BlockTest.move K ne x),
    AddMonoidHom.ext (B.root ne x)⟩)

def Supports (s : Shape K) (G : Type w) [Group G] [DistribMulAction G (V I K)]
    (d : Side) (i : I) (L : Set (Side × I)) :=
  ∀ e k, (e,k) ∈ L → ∀ x : K, Realizes G (push s d i (atom e k x))

theorem Levi.half (h : Levi s I G) (d : Side) {L : Set (Side × I)} (off : Away L i)
    (side : ∀ e k, (e,k) ∈ L → e = opp d) : Supports s G d i L := by
  intro e k m x
  rw [side _ _ m]
  have t := h d i k (off _ _ m).symm (weight s (opp d) x)
  rwa [step,weight_invol] at t

theorem Supports.on_basis {L : Set (Side × I)} (h : Supports s G d i L)
    {v : band K L} (m : v ∈ basis K L) : Realizes G (push s d i v.val) := by
  obtain ⟨e,k,t,x,w⟩ := show v.val ∈ axes K L from m
  rw [w]
  exact h _ _ t x


end QIso.Signed
