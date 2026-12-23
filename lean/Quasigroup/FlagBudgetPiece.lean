import Quasigroup.FlagBudgetExits

/-! Work in logarithms of quotient sizes. Every nonzero quotient costs at least one bit. There is no implicit cost for a zero quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagBudget
universe u v w
variable {τ x y z t c : ℝ} {a b d k n : ℕ}

abbrev Mass := {m : ℝ // 1 ≤ m}

def plus (x y : Mass) : Mass := ⟨x.val+y.val, by linarith [x.2,y.2]⟩

inductive Piece where
  | live : Mass → Piece
  | locked : Mass → Piece

open Piece

def weight : Piece → ℝ
  | live m | locked m => m.val

def cost (τ : ℝ) : Piece → ℝ
  | live m => liveCost τ m.val
  | locked m => fixedCost τ m.val

theorem bit (u : Piece) : 1 ≤ weight u := by
  cases u with
  | live m | locked m => exact m.property

theorem piece_cost (p : 4 ≤ τ) (u : Piece) :
    0 ≤ cost τ u ∧ cost τ u ≤ 23*τ*weight u := by
  cases u with
  | live m =>
    obtain ⟨a,b⟩ := live_bounds p m.2
    exact ⟨le_trans (by nlinarith [m.2]) a,b⟩
  | locked m =>
    obtain ⟨a,b⟩ := fixed_bounds p m.2
    exact ⟨a,b.trans (by rw [weight]; nlinarith [m.2])⟩

abbrev Row := List Piece
abbrev Board := List Row

def load (L : Row) := (L.map weight).sum
def credit (τ : ℝ) (L : Row) := (L.map (cost τ)).sum
def mass (D : Board) := load D.flatten
def value (τ : ℝ) (D : Board) := credit τ D.flatten
def height (D : Board) := D.flatten.length

theorem row_bound (p : 4 ≤ τ) (L : Row) :
    0 ≤ credit τ L ∧ credit τ L ≤ 23*τ*load L := by
  induction L with
  | nil => simp [credit,load]
  | cons u L ih =>
    rw [credit,List.map_cons,List.sum_cons,load,List.map_cons,List.sum_cons,mul_add]
    obtain ⟨a,b⟩ := piece_cost p u
    exact ⟨add_nonneg a ih.1,add_le_add b ih.2⟩

theorem value_bound (p : 4 ≤ τ) (D : Board) :
    0 ≤ value τ D ∧ value τ D ≤ 23*τ*mass D :=
  row_bound p _

end QIso.FlagBudget

