import Quasigroup.ParaTrace

/-! An entrywise description of the generated parameter group. This
also verifies that the trace-diagonal convention suffices to recover every legal matrix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

namespace Shape
variable (s : Shape K)

variable [Fintype I]

def sym (Y : Matrix I I K) := Matrix.of (fun i j => Y i j + s.star (Y j i))

theorem sym_good (Y : Matrix I I K) : s.Good (s.sym Y) := by
  induction Y using Matrix.induction_on' with
  | h_zero =>
    have e : s.sym (0 : Matrix I I K) = 0 := by ext; simp [sym]
    rw [e]; exact .zero
  | h_add X Y a b =>
    have e : s.sym (X+Y) = s.sym X + s.sym Y := by
      ext; simp only [sym,of_apply,add_apply,map_add]; abel
    rw [e]; exact .add a b
  | h_std_basis i j z =>
    have e : s.sym (single i j z) = s.pair i j z := by
      ext r c
      simp [sym,pair,single]
      by_cases h : i = c <;> by_cases g : j = r <;> simp [h,g]
    rw [e]; exact .entry ..

theorem complete (X : Matrix I I K)
    (pairing : ∀ i j, s.star (X j i) = X i j)
    (alt : s.Skew → ∀ i, X i i = 0) : s.Good X := by
  choose t ht using fun i => s.traced (pairing i i) (fun h => alt h i)
  let e := Fintype.equivFin I
  let Y := Matrix.of fun i j => if i = j then t i else if e i < e j then X i j else 0
  have eq : s.sym Y = X := by
    ext i j
    rcases eq_or_ne i j with rfl|ne
    · simp [sym,Y,ht]
    rcases lt_or_gt_of_ne (e.injective.ne ne) with l|l
    · simp [sym,Y,ne,ne.symm,l,l.not_gt]
    simp [sym,Y,ne,ne.symm,l,l.not_gt,pairing]
  rw [←eq]
  exact s.sym_good _

end Shape
end QIso.Parabolic
