import Quasigroup.RootScanEntry
import Quasigroup.PrimeCutsMetered

/-! The basis used in the membership scan already comes from the vector table. The auxiliary basis below transports it to the indexing convention of the census. -/
noncomputable section
set_option autoImplicit false
namespace QIso.RootScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
open Isolation
theorem label {V : Type u} [AddCommGroup V] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) V] (L : Deck V) {r : ℕ} (e : L.vectors.length = r) :
    ∃ b : Module.Basis (Fin r) (ZMod p) V, (List.ofFn fun i => b i) = L.vectors := by
  subst r
  exact ⟨L.basis p,by simp [L.basis_eq]⟩

omit [Finite G] [Fintype I] in
theorem coordinated : ∃ b : ∀ i, (D i).Basis, basisData D b = (fun i => (A i).vectors) := by
  choose b e using fun i => label (D i).p (A i) ((A i).length (D i).p)
  exact ⟨b,funext e⟩

omit [Fintype I] in
theorem list_cap {a : ℕ} (size : Nat.card G ≤ 2^a) (i : I) (M : List (D i).X)
    (small : 2^M.length ≤ Nat.card (D i).X) : M.length ≤ a :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (small.trans ((Nat.card_le_card_of_surjective _ (D i).onto).trans size))

end QIso.RootScan

