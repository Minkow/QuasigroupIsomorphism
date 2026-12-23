import Quasigroup.RefuteStream
import Mathlib.Logic.Equiv.Fin.Basic

/-! Use one natural number per instruction. Zero checks a clash, 1 through n split a point, the next n squared values force a product. Larger values are rejected. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable (P Q : Table (Fin n))

def encode : Token (Fin n) → ℕ
  | .clash => 0
  | .split i => i.val+1
  | .force i j => n+(finProdFinEquiv (i,j)).val+1

def parse (n : ℕ) : ℕ → Option (Token (Fin n))
  | 0 => some .clash
  | t+1 =>
    if h : t < n then some (.split ⟨t,h⟩)
    else if g : t-n < n*n then
      let a := finProdFinEquiv.symm ⟨t-n,g⟩
      some (.force a.1 a.2)
    else none

theorem parse_encode (a : Token (Fin n)) : parse n (encode a) = some a := by
  cases a with
  | clash => rfl
  | split i => simp [encode,parse,i.isLt]
  | force i j =>
    let t := finProdFinEquiv (i,j)
    have h : ¬ n+t.val < n := by omega
    rw [encode,parse,dif_neg h,Nat.add_sub_cancel_left,dif_pos t.isLt]
    change some (Token.force (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) = _
    rw [show finProdFinEquiv.symm t = (i,j) from finProdFinEquiv.symm_apply_apply _]

theorem limit (a : Token (Fin n)) : encode a < n*n+n+1 := by
  cases a with
  | clash => exact Nat.succ_pos _
  | split i => rw [encode]; omega
  | force i j =>
    rw [encode]
    have v := (finProdFinEquiv (i,j)).isLt
    omega

theorem bits (a : Token (Fin n)) : encode a < 2^((n.log2+1)*2) := by
  apply (limit a).trans_le
  rw [pow_mul]
  exact (show n*n+n+1 ≤ (n+1)^2 by nlinarith).trans
    (Nat.pow_le_pow_left Nat.lt_log2_self _)

end QIso.Refute

