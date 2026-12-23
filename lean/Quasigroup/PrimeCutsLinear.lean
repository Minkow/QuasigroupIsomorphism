import Quasigroup.PrimeCutsAction
import Quasigroup.PrimeCutsDepth
import Quasigroup.PrimeCutsBound

/-! Apply simultaneous restriction directly to a family of matrix representations with a soluble common kernel. The only size input is the cardinality of the product of their original spaces. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Separation
variable {I : Type u} [Fintype I] (p : I → ℕ) [∀ i, Fact (p i).Prime]
  {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
  (ρ : ∀ i, G →* (V i ≃ₗ[ZMod (p i)] V i))

def inputs (i : I) : Input G := fromLinear (ρ i)

omit [Fintype I] in
theorem common : start (inputs p ρ) = ⨅ i, (ρ i).ker :=
  iInf_congr fun i => original (ρ i)

theorem order : volume (inputs p ρ) = Nat.card (∀ i, V i) := by
  letI : ∀ i, Finite (V i) := fun i => Module.finite_of_finite (ZMod (p i))
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => volume_one (ρ i)

variable [Finite G] {p ρ}
theorem linear (law : ClassicalFacts.{u,u,u} c) (e : Function.Injective p)
    (m : Nat.card (∀ i, V i) ≤ 2^a) (r : 43 ≤ l) (k : cutoff c a ≤ l^2)
    (w : a^8 < 2^((l-14)/2)) (base : IsSolvable (⨅ i, (ρ i).ker : Subgroup G)) :
    let D := inputs p ρ
    ∃ (B : ∀ i, (D i).Answer l) (S : Cut.Section G (∀ i, (B i).W)),
      S.domain.index ≤ 2^((costLog a + (l+6))*a) ∧
      S.map.ker.map S.domain.subtype = kernel D ∧
      S.domain = joint (projections D B) ∧
      Subgroup.pi Set.univ (last D B a) ≤ (views (projections D B)).range ∧
      (∀ i, (last D B a i).map (B i).cut.map = ⊤) ∧
      level (kernel D) (a-1+1) ≤ ⨅ i, (ρ i).ker ∧
      (∀ j, a ≤ 2^j → derived (kernel D) j ≤ ⨅ i, (ρ i).ker) ∧
      l * ∑ i, Fintype.card (B i).A.I ≤ a ∧
      (∏ i, p i ^ (∑ j, ((B i).A.T j).degree)) ^ l ≤ 2^a ∧
      (∏ i, p i ^ (∑ j, ((B i).A.T j).degree * ((B i).U j).A.width)) ≤ 2^a := by
  let D := inputs p ρ
  have v : volume D ≤ 2^a := (order p ρ).le.trans m
  have init : IsSolvable (start D) := by rw [common]; exact base
  obtain ⟨B,h,cost,u,s,t,n,z,q⟩ := together law v e r k w init
  refine ⟨B,⟨_,_,h.onto,h.solvable⟩,cost,u,rfl,t,s,?_,?_,n,z,q⟩
  · rw [←common p ρ]
    exact class_bound _ (dimension v)
  · intro j h
    rw [←common p ρ]
    exact derived_bound _ (fun i => (dimension v i).trans h)

end QIso.PrimeCuts

