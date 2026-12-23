import Quasigroup.CyclicFieldData

/-! A reference interpretation of the computed keys. It identifies scalar multiplication on the entire module and therefore also the product of any two keys. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (gen : groupOf S = ⊤)
open FlagScan
set_option maxHeartbeats 680000

namespace Data
variable (D : Data G X) {Y : Type v} [AddCommGroup Y]
    {K : Type w} [Field K] [Module K Y] (ρ : G →* AddAut Y)

structure Model (D : Data G X) (Y : Type v) [AddCommGroup Y]
    (K : Type w) [Field K] [Module K Y] (ρ : G →* AddAut Y) where
  e : D.V ≃+ Y
  code : K →+ D.V
  injective : Function.Injective code
  one : code 1 = D.unit
  all : ∀ y, y ∈ D.keys ↔ ∃ k, code k = y
  equivariant : ∀ (g : G) z, e (g • z) = ρ g (e z)
  decode : ∀ k, e (code k) = k • e D.unit
  acts : ∀ k z, e (D.mul (code k) z) = k • e z
  count : D.q = Nat.card K
  rank : D.rank = finrank K Y

namespace Model
variable {D ρ} (M : Model D Y K ρ)

theorem product (c d : K) : D.mul (M.code c) (M.code d) = M.code (c*d) := by
  apply M.e.injective
  rw [M.acts,M.decode,M.decode,mul_smul]

end Model
end Data
end QIso.CyclicField

