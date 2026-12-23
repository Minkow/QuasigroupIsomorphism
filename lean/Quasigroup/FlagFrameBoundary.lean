import Quasigroup.FlagFrameChain

/-! Extend any increasing list of intervals constantly beyond its last member. Consecutive drops test exactly the identity on every listed quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
variable {V W : Flat B}
variable {a b : Mark B} {r l : Row B}

def edge : Flat B → Row B → ℕ → Flat B
  | L,_,0 => L
  | L,[],_+1 => L
  | _,a::r,k+1 => edge a.slot.hi r k

theorem edge_nil (L : Flat B) (n : ℕ) : edge L [] n = L := by cases n <;> rfl

theorem Chain.final (h : Chain L r U) (c : r.length ≤ n) : edge L r n = U := by
  induction r generalizing L n with
  | nil => exact (edge_nil _ _).trans h
  | cons a r ih =>
    cases n with
    | zero => simp at c
    | succ n => exact ih h.2 (Nat.le_of_succ_le_succ c)

theorem Chain.rise (h : Chain L r U) (n : ℕ) : edge L r n ≤ edge L r (n+1) := by
  induction r generalizing L n with
  | nil => rw [edge_nil,edge_nil]
  | cons a r ih =>
    cases n with
    | zero =>
      simp only [edge]
      exact h.1.le.trans a.slot.lt.le
    | succ n => exact ih h.2 n

theorem edge_preserved (p : Holds L g) (k : ∀ a ∈ r, a.slot.Stable g) (n : ℕ) :
    Holds (edge L r n) g := by
  induction r generalizing L n with
  | nil => rwa [edge_nil]
  | cons a r ih =>
    cases n with
    | zero => exact p
    | succ n => exact ih (k a (.head _)).upper (fun u t => k _ (.tail _ t)) n

def Drops (g : AddAut B.V) (L : Flat B) (r : Row B) :=
  ∀ j x, x ∈ edge L r (j+1) → g x - x ∈ edge L r j

theorem Chain.drops (h : Chain L r U) (p : Holds U g) :
    Drops g L r ↔ ∀ a ∈ r, a.slot.Quiet g := by
  induction r generalizing L with
  | nil =>
    have v : L = U := h
    exact ⟨fun _ _ m => (List.not_mem_nil m).elim,fun _ j x hx => by
      rw [edge_nil,v] at hx ⊢
      exact U.sub_mem (p hx) hx⟩
  | cons a r ih =>
    rw [List.forall_mem_cons,← ih h.2,h.1]
    constructor
    · exact fun z => ⟨fun x m => z 0 x (by simpa only [edge] using m),fun j => z (j+1)⟩
    rintro ⟨z,t⟩ (_|j) x m
    · exact z (by simpa only [edge] using m)
    exact t j x m

end QIso.FlagFrame

