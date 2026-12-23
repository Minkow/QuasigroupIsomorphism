import Quasigroup.GreedyStep

/-! A single scan suffices for an arbitrary list of input points. The count is a function of the actual successive domains, including previously imposed values. -/
set_option autoImplicit false
namespace QIso.Fourier.Greedy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {n : ℕ} [NeZero n]
variable {R : Rows A n} (V : Good R)
variable [DecidableEq A] (x : A) (a : ZMod n)

def fill (R : Rows A n) (l : List A) := l.foldl next R

def turns (R : Rows A n) : List A → ℕ
  | [] => 0
  | u::l => opened R u + turns (next R u) l

def read (R : Rows A n) (x : A) :=
  ((residues n).find? (fun a => decide ((x,a) ∈ R))).getD 0

omit [AddCommGroup A] in
theorem read_in (h : Has R x) : (x,read R x) ∈ R := by
  obtain ⟨a,h⟩ := h
  unfold read
  cases e : (residues n).find? (fun t => decide ((x,t) ∈ R)) with
  | some v => simpa using List.find?_some e
  | none => exact (List.find?_eq_none.mp e a (covers _) (decide_eq_true h)).elim

variable [Fintype A] [Module (ZMod n) A]
include V in
theorem scan (l : List A) :
    Good (fill R l) ∧ R ⊆ fill R l ∧ (∀ x ∈ l, Has (fill R l) x) ∧
    2^(turns R l)*R.card ≤ (fill R l).card := by
  induction l generalizing R with
  | nil => exact ⟨V,Subset.rfl,fun _ h => (List.not_mem_nil h).elim,
      by rw [turns,pow_zero,one_mul]; exact le_rfl⟩
  | cons u l ih =>
    obtain ⟨g,j,⟨a,h⟩,t⟩ := step V u
    obtain ⟨w,z,r,p⟩ := ih g
    change Good (fill (next R u) l) ∧ _
    refine ⟨w,fun _ m => z (j m),?_,?_⟩
    · intro x i
      rcases List.mem_cons.mp i with rfl|v
      · exact ⟨a,z h⟩
      exact r _ v
    rw [turns,add_comm,pow_add,mul_assoc]
    exact (Nat.mul_le_mul_left _ t).trans p

include V in
theorem completes (l : List A) :
    ∃ f : A →+ ZMod n, Extends f R ∧ ∀ u ∈ l, read (fill R l) u = f u := by
  obtain ⟨w,j,k,_⟩ := scan V l
  obtain ⟨f,t⟩ := w.full
  exact ⟨f,fun u h => t u (j h),fun u h => (t _ (read_in u (k _ h))).symm⟩

end QIso.Fourier.Greedy

