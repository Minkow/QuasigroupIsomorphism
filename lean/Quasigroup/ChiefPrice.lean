import Quasigroup.MinimalSoluble
import Quasigroup.AtomPrime

/-! Charge a new minimal normal subgroup by its own order. This
step only needs the price of its conjugation action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors
universe u v w
variable {G : Type u} [Group G] {A B C J Z : Subgroup G}
    {β : ℕ}

abbrev cent (A : Subgroup G) := centralizer (A : Set G)

theorem cent_flip (le : A ≤ cent B) : B ≤ cent A :=
  fun b hb => mem_centralizer_iff.mpr fun _ ha => (mem_centralizer_iff.mp (le ha) b hb).symm

theorem cent_sup (A B : Subgroup G) : cent (A ⊔ B) = cent A ⊓ cent B := by
  apply le_antisymm
  · exact le_inf (centralizer_le (show (A : Set G) ⊆ (↑(A ⊔ B : Subgroup G)) from
      (le_sup_left : A ≤ A ⊔ B))) (centralizer_le (show (B : Set G) ⊆ ↑(A ⊔ B : Subgroup G)
      from (le_sup_right : B ≤ A ⊔ B)))
  exact cent_flip (sup_le (cent_flip inf_le_left) (cent_flip inf_le_right))

def Price (G : Type u) [Group G] (β : ℕ) :=
  ∀ A : Subgroup G, ∀ a : Socle.Atom A,
    letI := a.normal
    Nat.card (Soluble.conjugate A).range ≤ Nat.card A ^ β

theorem atomElementary [Finite G] [IsSolvable G] (a : Socle.Atom A) :
    ∃ p, Elementary A p := by
  haveI : IsSolvable A := solvable_of_solvable_injective A.subtype_injective
  obtain ⟨p,pr,t⟩ := a.prime
  obtain ⟨comm,exp⟩ := t pr.ne_zero
  exact ⟨p,pr,fun x y => Subtype.ext (comm _ x.property _ y.property).eq,
    fun x => Subtype.ext ((coe_pow A x p).trans (exp _ x.property))⟩

theorem price [Finite G] [IsSolvable G] {a : ℝ}
    (order : PrimitivePrice.{u}) (linear : PrimitiveLinear.{u} a)
    (power : linearConstant a ≤ β) : Price G β := by
  intro A c
  obtain ⟨p,elem⟩ := atomElementary c
  letI := c.normal
  haveI : IsSolvable (Soluble.conjugate A).range :=
    solvable_of_surjective (Soluble.conjugate A).rangeRestrict_surjective
  have chief : Chief A := ⟨c.nonzero,c.minimal⟩
  have k := soluble_linear order linear elem chief.irreducible
  have b : (1:ℝ) < 2 := by norm_num
  have pos := Nat.card_pos (α := A)
  have u : (1:ℝ) ≤ Nat.card A := by exact_mod_cast pos
  have t : (Nat.card (Soluble.conjugate A).range : ℝ) ≤ (Nat.card A : ℝ)^β := by
    apply (Real.logb_le_logb b (by exact_mod_cast
      (Nat.card_pos (α := (Soluble.conjugate A).range))) (by positivity)).mp
    rw [Real.logb_pow]
    exact k.trans (mul_le_mul_of_nonneg_right power (Real.logb_nonneg b u))
  exact_mod_cast t

theorem cut_size [Finite G] (J : Subgroup G) (a : Socle.Atom A) (small : Price G β) :
    Nat.card J ≤ Nat.card (J ⊓ cent A : Subgroup G) * Nat.card A ^ β := by
  letI := a.normal
  let f := (Soluble.conjugate A).comp J.subtype
  have ker : f.ker.map J.subtype ≤ J ⊓ cent A := by
    rintro _ ⟨x,m,rfl⟩
    refine ⟨x.property,mem_centralizer_iff.mpr ?_⟩
    intro y hy
    have z : x.val*y*x.val⁻¹ = y :=
      congrArg (fun t : MulAut A => (t ⟨y,hy⟩).val) (MonoidHom.mem_ker.mp m)
    exact (mul_inv_eq_iff_eq_mul.mp z).symm
  have l : Nat.card f.ker ≤ Nat.card (J ⊓ cent A : Subgroup G) :=
    Nat.card_le_card_of_injective (fun x => (⟨x.val.val,ker ⟨_,x.property,rfl⟩⟩ : ↥(J ⊓ cent A)))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : ↥(J ⊓ cent A) => x.val) e)))
  have r : f.range ≤ (Soluble.conjugate A).range :=
    fun _ ⟨x,e⟩ => ⟨x.val,e⟩
  rw [←f.ker.card_mul_index,index_ker]
  exact Nat.mul_le_mul l ((Subgroup.card_le_of_le r).trans (small A a))

end QIso.Soluble.Linear
