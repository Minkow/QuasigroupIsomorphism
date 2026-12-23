import Quasigroup.ScalarOrbitDifference

/-! A single phase needs at most the number of input points in an orbit search, irrespective of its positive cyclic modulus. Character duality is used only to count the possible shifts. -/
set_option autoImplicit false
namespace QIso.ScalarOrbit
open Short Glue Schreier Flatten
universe u v w a b i j
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] {n : ℕ}
variable (q r : Scalar X n)

open Fourier Shifts
noncomputable section
open scoped Classical

variable [NeZero n]

def code (g : G) : Dual X :=
  if h : g ∈ (base q r G).source then
    (primitive n).compAddMonoidHom (linear q r h)
  else 0

theorem same_code {g h : G} (a : g ∈ (base q r G).source)
    (b : h ∈ (base q r G).source) (u : code q r g = code q r h) :
    h⁻¹*g ∈ (exact q r G).source := by
  rw [code,code,dif_pos a,dif_pos b] at u
  intro x
  have w := DFunLike.congr_fun u (g • x)
  have t : q.value (g⁻¹ • g • x) - q.value (g • x) =
      q.value (h⁻¹ • g • x) - q.value (g • x) := primitive_inj w
  rwa [inv_smul_smul,sub_left_inj,← mul_smul] at t

variable [Fintype X]

theorem capacity (G : Type u) [Group G] [DistribMulAction G X] :
    Small (base q r G).source (exact q r G).source (Fintype.card X) := by
  refine by_values (code q r) ?_ (fun _ a _ b => same_code q r a b)
  rw [Nat.card_eq_fintype_card,AddChar.card_eq]

end

end QIso.ScalarOrbit

