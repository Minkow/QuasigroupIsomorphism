import Quasigroup.TraceCharacters

/-! The annihilator of an additive rectangle group has order at
most its index. Orthogonality against every member of this
annihilator recovers membership, even over extension fields. -/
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

theorem card_hom (K A D : Type*) [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup D] [Module K D] [FiniteDimensional K A] [FiniteDimensional K D] :
    Nat.card (A →ₗ[K] D) = Nat.card K ^ (finrank K A * finrank K D) := by
  rw [Module.natCard_eq_pow_finrank (K := K),finrank_linearMap K K]

theorem characters (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] : Nat.card (V →+ ZMod p) = Nat.card V := by
  letI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  rw [Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv p).toEquiv,card_hom,finrank_self,mul_one]
  exact (Module.natCard_eq_pow_finrank (K := ZMod p)).symm

def polar (ψ : K →+ ZMod p) (X : AddSubgroup (D →ₗ[K] A)) : AddSubgroup (A →ₗ[K] D) where
  carrier := {y | ∀ x ∈ X, pairing ψ y x = 0}
  zero_mem' x _ := by rw [symmetric,map_zero]
  add_mem' := by
    intro y z a b x h
    rw [symmetric,map_add,symmetric x y,symmetric x z,a x h,b x h,zero_add]
  neg_mem' := by
    intro y a x h
    rw [symmetric,map_neg,symmetric x y,a x h,neg_zero]

variable [Finite K] [CharP K p] {ψ : K →+ ZMod p} (one : ψ 1 = 1)
include one

theorem all_characters : Function.Surjective (pairing (A := A) (D := D) ψ) := by
  letI : Finite (D →ₗ[K] A) := Module.finite_of_finite K
  letI : Finite ((D →ₗ[K] A) →+ ZMod p) :=
    Finite.of_injective (fun f => (f : (D →ₗ[K] A) → ZMod p)) (fun _ _ h => DFunLike.ext _ _ (congrFun h))
  letI := prime p K (D →ₗ[K] A)
  refine (((Nat.bijective_iff_injective_and_card _).mpr ⟨faithful one,?_⟩)).2
  rw [characters,card_hom,card_hom,mul_comm]

theorem polar_bound (X : AddSubgroup (D →ₗ[K] A)) :
    Nat.card (polar ψ X) ≤ X.index := by
  letI : Finite (D →ₗ[K] A) := Module.finite_of_finite K
  let M := (D →ₗ[K] A) ⧸ X
  letI : Finite (M →+ ZMod p) := Finite.of_injective (fun f => (f : M → ZMod p))
    (fun _ _ h => DFunLike.ext _ _ (congrFun h))
  letI : Module (ZMod p) M := AddCommGroup.zmodModule (by
    intro w
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective X w
    rw [←map_nsmul,←Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul,map_zero])
  let χ (y : polar ψ X) : M →+ ZMod p :=
    QuotientAddGroup.lift X (pairing ψ y.val) (fun x hx => y.property x hx)
  have inj : Function.Injective χ := by
    intro a b e
    apply Subtype.ext
    apply faithful one
    exact DFunLike.ext _ _ fun x => DFunLike.congr_fun e (QuotientAddGroup.mk' X x)
  exact (Nat.card_le_card_of_injective χ inj).trans_eq ((characters p M).trans X.index_eq_card.symm)

theorem recover (X : AddSubgroup (D →ₗ[K] A)) (x : D →ₗ[K] A)
    (h : ∀ y ∈ polar ψ X, pairing ψ y x = 0) : x ∈ X := by
  letI := prime p K (D →ₗ[K] A)
  by_contra ne
  obtain ⟨f,hf,e⟩ := (X.toZModSubmodule p).exists_dual_map_eq_bot_of_notMem
    (x := x) ne inferInstance
  obtain ⟨y,hy⟩ := all_characters one f.toAddMonoidHom
  apply hf
  have m : y ∈ polar ψ X := by
    intro w hw
    rw [hy]
    exact (Submodule.mem_bot (R := ZMod p)).mp
      (e ▸ Submodule.mem_map_of_mem (f := f) (show w ∈ X.toZModSubmodule p from hw))
  have t := h y m
  rw [hy] at t
  exact t

end QIso.SmallIndex
