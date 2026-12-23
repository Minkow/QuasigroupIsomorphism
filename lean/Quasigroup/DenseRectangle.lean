import Quasigroup.RectangleCount
import Quasigroup.BoundedRanks

/-! A pair of large additive rectangle subgroups with product
in a third one forces an entire prescribed rectangular space
inside that third subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open LinearMap Module
universe u v w t r s
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {D : Type w} [AddCommGroup D] [Module K D]
    {B : Type t} [AddCommGroup B] [Module K B]

variable {p : ℕ} [Fact p.Prime] [FiniteDimensional K A] [FiniteDimensional K D]

omit [FiniteDimensional K A] in
theorem trace_vanish (f : D →ₗ[K] D) (W : Submodule K D)
    (into : ∀ d, f d ∈ W) (kill : ∀ w ∈ W, f w = 0) : trace K D f = 0 := by
  let t := f.codRestrict W into
  have e : t.comp W.subtype = 0 := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (kill x x.property)
  change trace K D (W.subtype.comp t) = 0
  rw [trace_comp_comm',e,map_zero]

theorem rectangle (p : ℕ) [Fact p.Prime] [CharP K p] [Finite K] [FiniteDimensional K B]
    (X : AddSubgroup (B →ₗ[K] A)) (Y : AddSubgroup (D →ₗ[K] B)) (Z : AddSubgroup (D →ₗ[K] A))
    (mult : ∀ x ∈ X, ∀ y ∈ Y, x.comp y ∈ Z) (r : ℕ) (pos : 0 < finrank K B)
    (size : X.index * Y.index < Nat.card K ^ (finrank K B * (r+1))) :
    ∃ U : Submodule K A, ∃ W : Submodule K D,
      finrank K A ≤ finrank K U + 2*r ∧ finrank K W ≤ 2*r ∧
      ∀ z : D →ₗ[K] A, (∀ d, z d ∈ U) → (∀ d ∈ W, z d = 0) → z ∈ Z := by
  obtain ⟨ψ,one⟩ := coordinate p K
  have h (t : A →ₗ[K] D) (ht : t ∈ polar ψ Z) : finrank K (range t) ≤ r := by
    have c := (rank_count one X Y mult t ht).trans_lt size
    exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_left pos).mp ((Nat.pow_lt_pow_iff_right Finite.one_lt_card).mp c))
  obtain ⟨U,W,a,b,d⟩ := compress r _ h
  refine ⟨U,W,a,b,fun z into kill => recover one _ _ ?_⟩
  intro y hy
  change ψ (trace K D (y.comp z)) = 0
  rw [trace_vanish _ W (fun x => d y hy _ (into x))
    (fun x hx => by rw [comp_apply,kill x hx,map_zero]),map_zero]

end QIso.SmallIndex
