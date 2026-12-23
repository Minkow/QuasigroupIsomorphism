import Quasigroup.CrossTransfer
import Quasigroup.ChiefPrime

/-! Use the same fourth-power gap for every elementary abelian
chief factor encountered in the induction on the radical. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type u} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {W : Type u} [Group W] {π : G →* W}

open Extension

def additive {A : Type u} [CommGroup A] (α : G →* MulAut A) : Rep G (Additive A) :=
  MonoidHom.toHomUnits {
    toFun := fun g => (MulEquiv.toAdditive (α g)).toAddMonoidHom
    map_one' := by rw [map_one]; rfl
    map_mul' := fun x y => by rw [map_mul]; rfl }

theorem trivial_aut {A : Type u} [CommGroup A] {α : G →* MulAut A}
    (e : (additive α).ker = ⊤) (g : G) : α g = 1 := by
  have k := (act_iff (additive α) g).mpr (by rw [e]; trivial)
  apply MulEquiv.ext
  intro x
  exact congrArg (fun f : End (Additive A) => (f (Additive.ofMul x)).toMul) k

theorem Gap.chief (prime : p.Prime) (gap : Gap W p (a^4)) : NoSmall W p a := by
  intro P _ _ f onto pf pg _ A h fin l pl ne c ord size α g
  haveI : Fact p.Prime := ⟨prime⟩
  haveI := pg.isNilpotent
  letI : CommGroup A := { h with mul_comm := fun x y => (c x y).eq }
  have t : Small (Additive A) l a := by
    constructor
    · intro x
      apply Additive.toMul.injective
      rw [toMul_nsmul,ord]
      rfl
    rw [Nat.card_congr Additive.toMul]
    exact size
  exact trivial_aut (Gap.kernel onto ((Nat.coprime_primes prime pl).mpr ne.symm) gap pf t (additive α)) g

theorem Gap.linear [Finite G] [Fact p.Prime] (gap : Gap W p (a^4)) (c : Closed W)
    (pf : Perfect (⊤ : Subgroup G)) (f : G →* W) (onto : Function.Surjective f)
    [IsSolvable f.ker] (size : Nat.card f.ker ≤ 2^a)
    {N : Type*} [Fintype N] [DecidableEq N] {k : Type*} [Field k] [CharP k p]
    {m : ℕ} (dim : Fintype.card N = 4*m)
    (g : Matrix.SpecialLinearGroup N k →* W) (epi : Function.Surjective g)
    (large : 3 ≤ m) (ratio : a*10 ≤ m^2*b) :
    IsPGroup p f.ker ∧ ClassLE f.ker (Corners.classCap b) :=
  linear_kernel c (gap.chief Fact.out) pf f onto size dim g epi large ratio

end QIso.Cross
