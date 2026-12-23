import Quasigroup.FibreNodeFinal
import Quasigroup.FibreNodeRoute
import Quasigroup.FibreSizeSimple

/-! The final projection is taken through the actual image, even if the system has no simple positions. The auxiliary label space is bounded by the square of the sum of the batch orders. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreNode
open Consistency Glue Glue.Active Equiv
universe u
variable {I G H J X : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} (B : Extension.Tests π J)
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000
open Finset
variable {K : I → Type u} [∀ i, Group (K i)] [Fintype I] (F : SimpleBuild K)

abbrev nonab (i : F.Index) := F.nonab i.1 i.2
abbrev finish (D : Extension K π) (B : Extension.Tests π J) (n : ℕ) :=
  Route.last (F.flat D) (nonab F) B n

omit [∀ i, Group (T i)] in
theorem label_size [∀ i, Finite (T i)] :
    Nat.card (Label T) ≤ Nat.card (Σ i, T i)^2 := by
  let f : Label T → (Σ i, T i) × (Σ i, T i) :=
    fun z => (⟨z.1,z.2.1⟩,⟨z.1,z.2.2⟩)
  have inj : Function.Injective f := by
    rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
    obtain ⟨p,q⟩ := Prod.mk.inj h
    obtain rfl : i = j := (Sigma.mk.inj p).1
    have u : a = c := sigma_mk_injective p
    have v : b = d := sigma_mk_injective q
    rw [u,v]
  rw [sq,← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ inj

theorem space :
    Nat.card (Label F.Factor) ≤ (∑ i, Nat.card (K i))^2 :=
  label_size.trans (Nat.pow_le_pow_left (FibreSize.all_factors F) 2)

theorem positions : 2^Fintype.card F.Index ≤ Glue.Active.size K := by
  rw [Glue.Active.size,Nat.card_congr F.pack.toEquiv,Nat.card_pi]
  simpa only [prod_const,card_univ] using prod_le_prod' (s := univ)
    (fun i _ => (show 2 ≤ Nat.card (F.Factor i) from Finite.one_lt_card))

theorem projected (D : Extension K π) (n : ℕ) (g : G) :
    g ∈ F.projection D B n ↔ g ∈ π.range ∧ (finish F D B n).covers g := by
  constructor
  · rintro ⟨a,rfl,t⟩
    exact ⟨⟨a,rfl⟩,(Route.ending (D := F.flat D) (na := nonab F) (n := n) B a).mpr t⟩
  · rintro ⟨⟨a,rfl⟩,t⟩
    exact ⟨a,rfl,(Route.ending (D := F.flat D) (na := nonab F) (n := n) B a).mp t⟩

end QIso.FibreNode

