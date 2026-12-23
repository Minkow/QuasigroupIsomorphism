import Quasigroup.LatinFamily

/-! An independent obstruction to isotopy. A pair of distinct rows whose relative permutation is an involution survives relabeling, but need not survive transposition. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u}
  {P Q R : Table α} {n : ℕ}

def transpose (P : Table α) : Table α where
  mul i j := P.mul j i
  left i := P.right i
  right i := P.left i

theorem transposed (P : Table α) :
    Valid P (transpose P) (Equiv.swap 0 1) (fun _ => 1) := by
  intro x
  simp [Cell,rename,move,transpose,Equiv.swap_apply_def]

abbrev Paired (P : Table α) (i j : α) :=
  ∀ x y, P.mul i x = P.mul j y → P.mul i y = P.mul j x

theorem paired {r c s : Perm α} (u : P.Isotopy Q r c s)
    {i j : α} (b : Paired P i j) : Paired Q (r i) (r j) := by
  intro x y
  obtain ⟨x,rfl⟩ := c.surjective x
  obtain ⟨y,rfl⟩ := c.surjective y
  rw [← u i x,← u j y,← u i y,← u j x,s.injective.eq_iff,s.injective.eq_iff]
  exact b x y

theorem obstruction {i j : α} (e : i ≠ j) (b : Paired P i j)
    (v : ∀ a c, Paired Q a c → a = c) : ¬∃ r c s, P.Isotopy Q r c s := by
  rintro ⟨r,c,s,t⟩
  exact e (r.injective (v _ _ (paired t b)))

end QIso.Latin

