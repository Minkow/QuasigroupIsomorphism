import Quasigroup.FlagFrameCuts

/-! Represent each flag as a list of strict successive intervals, with an activity bit per quotient. A replacement is confined to a sublist with the same two endpoints. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
variable {V W : Flat B}

structure Mark (B : Axis.{u}) where
  slot : Slice B
  live : Bool

abbrev Row (B : Axis.{u}) := List (Mark B)

def Chain : Flat B → Row B → Flat B → Prop
  | L,[],U => L = U
  | L,a::r,U => L = a.slot.lo ∧ Chain a.slot.hi r U

structure Flag (B : Axis.{u}) where
  entries : Row B
  valid : Chain ⊥ entries ⊤

variable {a b : Mark B} {r l : Row B}

theorem Chain.append (h : Chain L l U) (t : Chain U r V) : Chain L (l++r) V := by
  induction l generalizing L with
  | nil =>
    change L = U at h
    exact h.symm ▸ t
  | cons a l ih => exact ⟨h.1,ih h.2⟩

theorem Chain.chop (h : Chain L (l ++ a::r) U) :
    Chain L l a.slot.lo ∧ Chain a.slot.hi r U := by
  induction l generalizing L with
  | nil => exact h
  | cons b l ih =>
    have f := ih h.2
    exact ⟨⟨h.1,f.1⟩,f.2⟩

theorem Chain.at_piece (h : Chain L (l ++ a::r) U) (k : Chain a.slot.lo (b::[]) a.slot.hi) :
    Chain L (l ++ b::r) U := by
  have v := h.chop.1.append (k.append h.chop.2)
  exact v

theorem Chain.le (h : Chain L r U) : L ≤ U := by
  induction r generalizing L with
  | nil => exact (show L = U from h).le
  | cons a r ih => exact h.1.le.trans (a.slot.lt.le.trans (ih h.2))

theorem Chain.bounds (h : Chain L r U) (m : a ∈ r) : L ≤ a.slot.lo ∧ a.slot.hi ≤ U := by
  obtain ⟨l,r,e⟩ := List.append_of_mem m
  rw [e] at h
  exact ⟨h.chop.1.le,h.chop.2.le⟩

theorem Chain.ordered (h : Chain L r U) (m : a ∈ r) (n : b ∈ r) :
    a = b ∨ a.slot.hi ≤ b.slot.lo ∨ b.slot.hi ≤ a.slot.lo := by
  induction r generalizing L with
  | nil => contradiction
  | cons z r ih =>
    rcases List.mem_cons.mp m with rfl|hm
    · rcases List.mem_cons.mp n with rfl|n
      · exact Or.inl rfl
      exact Or.inr (Or.inl (h.2.bounds n).1)
    rcases List.mem_cons.mp n with rfl|n
    · exact Or.inr (Or.inr (h.2.bounds hm).1)
    exact ih h.2 hm n

theorem Chain.nodup (h : Chain L r U) : r.Nodup := by
  induction r generalizing L with
  | nil => exact .nil
  | cons a r ih =>
    exact List.nodup_cons.mpr ⟨fun m => a.slot.lt.not_ge (h.2.bounds m).1,ih h.2⟩

end QIso.FlagFrame

