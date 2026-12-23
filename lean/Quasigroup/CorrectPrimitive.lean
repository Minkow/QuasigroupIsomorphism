import Quasigroup.DistanceRepresent

/-! An address is primitive if it pairs to one. Every nonprimitive address has a common nonzero annihilator, also for a product modulus. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


abbrev Address (n r : ℕ) := Fin r → ZMod n

def dot (a : Address n r) : Address n r →+ ZMod n :=
  AddMonoidHom.mk' (fun b => ∑ i, a i*b i)
    (by intro x y; simp only [Pi.add_apply,mul_add,sum_add_distrib])

def Primitive (a : Address n r) := ∃ b, dot a b = 1

omit [NeZero n] in
theorem single (a : Address n r) (i : Fin r) : dot a (Pi.single i 1) = a i := by
  change (∑ j, a j * (Pi.single i 1 : Address n r) j) = a i
  simp [Pi.single_apply,mul_ite]

theorem proper {H : AddSubgroup (ZMod n)} (v : 1 ∉ H) : Fintype.card H < n := by
  have z := Fintype.card_le_of_injective (fun x : H => x.val) Subtype.val_injective
  rw [ZMod.card] at z
  by_contra! u
  have e : Fintype.card H = Fintype.card (ZMod n) := by rw [ZMod.card]; exact z.antisymm u
  have b := (Fintype.bijective_iff_injective_and_card (fun x : H => x.val)).mpr
    ⟨Subtype.val_injective,e⟩
  obtain ⟨x,t⟩ := b.2 1
  exact v (t ▸ x.property)

theorem subgroup (H : AddSubgroup (ZMod n)) (v : 1 ∉ H) :
    ∃ c : ZMod n, c ≠ 0 ∧ ∀ y ∈ H, c*y = 0 := by
  have h := proper v
  refine ⟨Fintype.card H,?_,?_⟩
  · rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun b => h.not_ge (Nat.le_of_dvd Fintype.card_pos b)
  intro z t
  let y : H := ⟨z,t⟩
  have b : Fintype.card H • y = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp addOrderOf_dvd_card
  rw [← nsmul_eq_mul]
  change Fintype.card H • y.val = 0
  rw [← AddSubgroup.coe_nsmul,b]
  rfl

theorem annihilator {a : Address n r} (v : ¬Primitive a) :
    ∃ c : ZMod n, c ≠ 0 ∧ ∀ i, c*a i = 0 := by
  obtain ⟨c,u,h⟩ := subgroup (dot a).range v
  exact ⟨c,u,fun i => h _ ⟨Pi.single i 1,single a i⟩⟩

end QIso.Correct

