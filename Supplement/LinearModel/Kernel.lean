import Supplement.LinearModel.Lift
import Supplement.Abelian.Periodic

/-!
# A fixed matrix entry separates scalar cosets

A proper kernel is central. On matrices with a prescribed nonzero
entry, equality of the operators therefore implies matrix equality.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}

theorem equal (h : 5 ≤ Fintype.card N) (proper : R.ker ≠ ⊤)
    (e : R x = R y) (a : x.val i j = y.val i j) (b : y.val i j ≠ 0) : x = y := by
  have m : x*y⁻¹ ∈ R.ker := by rw [MonoidHom.mem_ker,map_mul,e,←map_mul,mul_inv_cancel,map_one]
  obtain ⟨r,_,s⟩ := SpecialLinearGroup.mem_center_iff.mp (Special.central h proper m)
  have t : scalar N r * y.val = x.val := by
    rw [s,←SpecialLinearGroup.coe_mul,inv_mul_cancel_right]
  have c := congrArg (fun M : Matrix N N K => M i j) t
  change (scalar N r * y.val) i j = x.val i j at c
  rw [Matrix.scalar_apply,Matrix.diagonal_mul,a] at c
  have z := mul_right_cancel₀ b (c.trans (one_mul _).symm)
  rw [z,map_one,Matrix.one_mul] at t
  exact Subtype.ext t.symm

theorem visible (h : 5 ≤ Fintype.card N) (proper : R.ker ≠ ⊤) (ij : i ≠ j)
    {a : K} (nz : a ≠ 0) : R (move K ij a) ≠ 1 := by
  intro e
  have p := equal (i := i) (j := i) h proper (e.trans (map_one R).symm)
    (by simp [move,transvection,ij.symm]) (by simp)
  have u := congrArg (fun g : SpecialLinearGroup N K => g.val i j) p
  exact nz (by simpa [move,transvection,ij] using u)

attribute [local instance] finiteOps

theorem family [Finite V] (p : ℕ) [Fact p.Prime] [CharP (Ops V) p]
    {I : Type w} {n : ℕ} (pos : 0 < n) (coprime : p.Coprime n)
    (h : 5 ≤ Fintype.card N) (proper : R.ker ≠ ⊤) (x : I → SpecialLinearGroup N K)
    (m : Function.Injective x) (a : ∀ t, (x t).val i j = 1)
    (b : ∀ s t, Commute (x s) (x t)) (c : ∀ t, x t ^ n = 1) : Nat.card I ≤ Nat.card V := by
  let S := Set.range (fun t => R (x t))
  let f (t : I) : Subring.closure S := ⟨R (x t),Subring.subset_closure ⟨t,rfl⟩⟩
  have d : Function.Injective f := fun s t e =>
    m (equal h proper (congrArg Subtype.val e) ((a s).trans (a t).symm) (by rw [a]; exact one_ne_zero))
  refine (Nat.card_le_card_of_injective _ d).trans (Commuting.bound S p ?_ pos coprime ?_)
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    exact (b s t).map R
  rintro _ ⟨t,rfl⟩
  rw [←map_pow,c,map_one]

end QIso.Supplement.LinearModel
