import Quasigroup.ExplicitPositionMix
import Quasigroup.HyperbolicPoint

/-! The full natural module over its prime field is faithful and needs only vector slots. Zero covectors fit the common input format. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
open Parabolic Hyperbolic
namespace Forms
variable (K : Type u) [Field K] [Finite K] (N : Type v) [Fintype N]
    {b : ℝ} {n : ℕ}

def space : Axis.{max u v} where
  V := V N K
  p := ringChar K
  prime := CharP.char_is_prime K _
  exponent x := by
    rw [← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K (ringChar K),zero_smul]

theorem size : Nat.card (space K N).V = Nat.card K ^ (2*Fintype.card N) := by
  change Nat.card (V N K) = _
  rw [V,Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α := N),two_mul,pow_add]

variable {K N}
variable (C : Subgroup (Aut N K))

def action : C →* AddAut (space K N).V := DistribMulAction.toAddAut C (V N K)

theorem faithful : Function.Injective (action C) := by
  intro f g t
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  exact DFunLike.congr_fun t x

structure Range (N : Type v) [Fintype N] (K : Type u) [Field K] (b : ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ b
  rank : 27000*(1+2*b) ≤ Fintype.card N
  index : Real.logb (Nat.card K) n ≤ b*(2*Fintype.card N)

omit [Finite K] in
theorem Range.large (d : Range N K b n) : 18 ≤ Fintype.card N := by
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith [d.nonneg,d.rank]

def factor {s : Shape K} (e : C = elementaryGroup s N) (d : Range N K b n) :
    Factor.{max u v,max u v,z} C (space K N) n where
  rep := action C
  inj := faithful C
  slots := ⌊26880*b+8⌋₊
  find U _ _ small x := by
    obtain ⟨L,a,h⟩ := point_list x e d.nonneg d.rank
      ((compare_degree (K := K) x small).trans d.index)
    refine ⟨SmallIndex.pad _ L.get,0,fun g m _ => h g ?_⟩
    intro w t
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp t
    have k := m (Fin.castLE a j)
    rw [SmallIndex.unpad] at k
    exact k

end Forms

end QIso.ExplicitPosition

