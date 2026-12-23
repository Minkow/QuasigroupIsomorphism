import Quasigroup.DistanceCoprime

/-! Separate two coprime torsion subgroups by explicit injections. The cardinal bounds need no chosen bases. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}

def part (m : ℕ) (X : Type u) [AddCommGroup X] : AddSubgroup X :=
  (nsmulAddMonoidHom m).ker

theorem part_zero (x : part m X) : m • (x : X) = 0 := x.property

theorem part_exp (x : part m X) : m • x = 0 :=
  Subtype.ext ((part m X).coe_nsmul x m |>.trans (part_zero x))

variable (h : m.Coprime n)
include h

theorem bound [Fintype X] (w : ∀ x : X, (m*n) • x = 0) :
    Fintype.card X ≤ Fintype.card (part m X) * Fintype.card (part n X) := by
  let e (x : X) : (part m X) × (part n X) :=
    (⟨n • x,show m • (n • x) = 0 by rw [← mul_smul,w]⟩,
     ⟨m • x,show n • (m • x) = 0 by rw [← mul_smul,mul_comm,w]⟩)
  rw [← Fintype.card_prod]
  apply Fintype.card_le_of_injective e
  intro x y v
  have b : m • x = m • y := congrArg (fun z : part m X × part n X => z.2.val) v
  have c : n • x = n • y := congrArg (fun z : part m X × part n X => z.1.val) v
  exact sub_eq_zero.mp (disjoint h (by rw [smul_sub,b,sub_self] : m • (x-y) = 0)
    (by rw [smul_sub,c,sub_self]))

def combine (x : X) (u : part m X × part n X) := x+u.1.val+u.2.val

theorem combine_injective (x : X) :
    Function.Injective (combine (m := m) (n := n) x) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  change x+a.val+b.val = x+c.val+d.val at e
  have w : a.val-c.val = d.val-b.val := by
    calc
      _ = (x+a.val+b.val)-(x+c.val+d.val)+(d.val-b.val) := by abel
      _ = _ := by rw [e,sub_self,zero_add]
  have y := disjoint h
    (show m • (a.val-c.val) = 0 by rw [smul_sub,part_zero,part_zero,sub_zero])
    (by rw [w,smul_sub,part_zero,part_zero,sub_zero])
  have z := w.symm.trans y
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp y)) (Subtype.ext (sub_eq_zero.mp z).symm)

end QIso.Distance

