import Quasigroup.FlagFrameSigned

/-! Agreement on ordered images of independent names fixes their whole span after correcting by the representative. Agreement on unbased images asks only for setwise stabilization. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable (B : Axis.{u}) {m n d : ℕ} {τ : ℝ}
open Wiring.Copies Finset Concentration

abbrev spanOf (x : Fin m → B.V) := Submodule.span (ZMod B.p) (Set.range x)

theorem span_bits {x : Fin m → B.V} (u : LinearIndependent (ZMod B.p) x) :
    logOrder (spanOf B x) = m * Real.logb 2 B.p := by
  rw [logOrder,spanOf,Module.natCard_eq_pow_finrank (K := ZMod B.p),finrank_span_eq_card u,
    Fintype.card_fin,Nat.card_eq_fintype_card,ZMod.card,logCount_pow]

theorem agree (x : Fin m → B.V) (a b : AddAut B.V) (e : a ∘ x = b ∘ x) :
    pointwise B (spanOf B x).toAddSubgroup (a⁻¹*b) := by
  have w : Set.EqOn (B.action a) (B.action b) (Set.range x) := by
    rintro _ ⟨i,rfl⟩
    exact congrFun e i
  intro y v
  have t : a y = b y := LinearMap.eqOn_span w v
  change a⁻¹ (b y) = y
  rw [← t,AddAut.apply_inv_self]

theorem same_subspace (L : Flat B) (a b : AddAut B.V)
    (e : subImage B.p a L = subImage B.p b L) :
    setwise B L.toAddSubgroup (a⁻¹*b) := by
  intro y m
  have v : b y ∈ subImage B.p a L := by
    rw [e]
    exact AddSubgroup.mem_map.mpr ⟨y,m,rfl⟩
  exact AddSubgroup.mem_map_equiv.mp v

theorem length_price {x : Fin m → B.V} (u : LinearIndependent (ZMod B.p) x)
    (large : 1 ≤ m) : Real.logb 2 B.p ≤ logOrder (spanOf B x) ∧
    (m : ℝ) ≤ logOrder (spanOf B x) := by
  rw [span_bits B u]
  have a := B.log_prime
  have t : (1:ℝ) ≤ m := by exact_mod_cast large
  constructor <;> nlinarith

end QIso.FlagFrame

