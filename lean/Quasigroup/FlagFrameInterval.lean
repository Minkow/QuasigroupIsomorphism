import Quasigroup.FlagFrameSize

/-! Splitting and joining use the same intermediate subspace. The mass of a lower child is exactly the log order of the cutting subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
namespace Slice
variable (D : Slice B)

theorem nontrivial : Nontrivial D.axis.V := by
  obtain ⟨x,h,u⟩ := SetLike.exists_of_lt D.lt
  exact ⟨D.read x,0,fun e => u ((D.read_zero h).mp e)⟩

theorem bit : 1 ≤ logOrder D.axis.V := by
  letI := D.nontrivial
  exact (show (1:ℝ) = Real.logb 2 ((2^1:ℕ):ℝ) by rw [logCount_two,Nat.cast_one]).trans_le
    (logCount_mono (by simpa using Finite.one_lt_card (α := D.axis.V)))

def mass : FlagBudget.Mass := ⟨logOrder D.axis.V,D.bit⟩

theorem gain : logOrder D.hi = logOrder D.lo + D.mass.val := by
  rw [logOrder,D.size,logCount_mul Nat.card_pos Nat.card_pos]
  rfl

def merge (E : Slice B) (h : D.hi = E.lo) : Slice B :=
  ⟨D.lo,E.hi,lt_trans D.lt (h.symm ▸ E.lt)⟩

theorem mass_merge (E : Slice B) (h : D.hi = E.lo) :
    (D.merge E h).mass = FlagBudget.plus D.mass E.mass := by
  apply Subtype.ext
  change (D.merge E h).mass.val = D.mass.val + E.mass.val
  have a : logOrder E.hi = logOrder D.lo + (D.merge E h).mass.val := (D.merge E h).gain
  have b := D.gain
  rw [h] at b
  linarith [E.gain]

variable {Y : AddSubgroup D.axis.V} (nz : ⊥ < Y) (ne : Y < ⊤)

def low (nz : ⊥ < Y) : Slice B := ⟨D.lo,D.pre Y,lt_of_le_not_ge (D.lower _) fun h =>
  nz.not_ge ((D.pre_le Y ⊥).mp (by rwa [pre_bot]))⟩

def high (ne : Y < ⊤) : Slice B := ⟨D.pre Y,D.hi,lt_of_le_not_ge (D.upper _) fun h =>
  ne.not_ge ((D.pre_le ⊤ Y).mp (by rwa [pre_top]))⟩

theorem low_bits : (D.low nz).mass.val = logOrder Y := by
  have u : logOrder (D.pre Y) = logOrder D.lo + (D.low nz).mass.val := (D.low nz).gain
  rw [logOrder,pre_size,logCount_mul Nat.card_pos Nat.card_pos] at u
  exact (add_left_cancel u).symm

theorem high_bits : (D.high ne).mass.val = Real.logb 2 Y.index := by
  have u : logOrder D.hi = logOrder (D.pre Y) + (D.high ne).mass.val := (D.high ne).gain
  have t := Y.card_eq_card_quotient_mul_card_addSubgroup
  have q : logOrder D.axis.V = Real.logb 2 Y.index + logOrder Y := by
    rw [logOrder,t,logCount_mul Nat.card_pos Nat.card_pos]
    rfl
  rw [logOrder,logOrder,pre_size,D.size,logCount_mul Nat.card_pos Nat.card_pos,
    logCount_mul Nat.card_pos Nat.card_pos] at u
  unfold logOrder at q
  linarith

end Slice

end QIso.FlagFrame

