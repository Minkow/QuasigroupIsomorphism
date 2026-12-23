import Quasigroup.PairedAxes

/-! Recover the symmetry scalar from a single reversed pairing.
No change of basis or norm extraction is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

variable [StarRing (End K V)]

namespace Axes
variable (P : Axes K V)

theorem on_axis (x : V) : P.coefficient x P.D.v = P.A.fieldMap (P.A.l x) := by
  calc
    _ = P.coefficient (P.A.projection x) P.D.v := by rw [P.balance,P.fixed]
    _ = _ := by rw [Axis.projection,Axis.col_apply,P.left,P.normalize,mul_one]

theorem other (x : V) :
    P.coefficient P.D.v x = P.A.l x * P.coefficient P.D.v P.A.v := by
  calc
    _ = P.coefficient P.D.v (P.A.projection x) := by rw [P.reverse_balance,P.fixed]
    _ = _ := by rw [Axis.projection,Axis.col_apply,P.right]

theorem swap (x y : V) :
    P.coefficient y x = P.coefficient P.D.v P.A.v * P.A.fieldMap (P.coefficient x y) := by
  obtain ⟨a,rfl⟩ := send (K := K) P.D.ne y
  rw [P.balance,P.reverse_balance a x P.D.v,P.on_axis,P.other,Axis.involutive,mul_comm]

def form : Form K V where
  σ := P.A.fieldMap
  ε := P.coefficient P.D.v P.A.v
  val := P.coefficient
  add x y z := by rw [coefficient,map_add,map_add]; rfl
  scale := P.right
  swap := P.swap
  reg := P.regular

end Axes

structure WithAdjoint (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [StarRing (End K V)] where
  form : Form K V
  balanced : ∀ a : End K V, ∀ x y, form (a x) y = form x (star a y)

def equipped (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
    [StarRing (End K V)] [Nontrivial V] : WithAdjoint K V :=
  let P := Classical.choice (Axes.exists_axes K V)
  ⟨P.form,P.balance⟩

end QIso.Sesqui
