import Quasigroup.IsolationClassical
import Quasigroup.HyperbolicNormal
import Quasigroup.HyperbolicNatural
import Quasigroup.HyperbolicFactor
import Quasigroup.OrdinaryCoordinates

/-! The only growth test for the independent-coordinate argument is an eighth power versus the defining rank. It applies without divisibility by four. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
open Parabolic Hyperbolic Matrix
variable {K : Type u} [Field K] [CharP K p] {N : Type} [Fintype N] [DecidableEq N]
    {s : Shape K}

theorem linear (K : Type u) [Field K] [CharP K p] (r : 9 ≤ Fintype.card N)
    (cost : a^8 < 2^(Fintype.card N - 2)) :
    Target (SpecialLinearGroup N K) p a :=
  ⟨Ordinary.perfect_sl r K,fourth_gap (MonoidHom.id _)
    (full_normal (Function.surjective_id)) cost⟩

theorem split (s : Shape K) (r : 4 < Fintype.card N)
    (cost : a^8 < 2^(Fintype.card N - 2)) :
    Target (elementaryGroup s N) p a :=
  ⟨internal_perfect s r,fourth_gap (embedded s N) (Hyperbolic.normal s r) cost⟩

omit [DecidableEq N] in
theorem natural {P : Subgroup (Aut N K)} (e : P = elementaryGroup s N)
    (r : 4 < Fintype.card N) (cost : a^8 < 2^(Fintype.card N - 2)) :
    Target P p a := by
  subst P
  exact split s r cost

omit [DecidableEq N] in
theorem sp [Finite K] (o : (2:K) ≠ 0) (r : 4 < Fintype.card N)
    (cost : a^8 < 2^(Fintype.card N - 2)) :
    Target (Sp K N) p a := natural (symplectic o _) r cost

omit [DecidableEq N] in
theorem omega_plus (K : Type u) [Field K] [CharP K p] (r : 18 ≤ Fintype.card N)
    (cost : a^8 < 2^(Fintype.card N - 2)) :
    Target (OmegaPlus K N) p a := natural (orthogonal _ r) (by omega) cost

omit [DecidableEq N] in
theorem su [Finite K] {σ : K ≃+* K} (e : Function.Involutive σ) (mv : ∃ x, σ x ≠ x)
    (r : 18 ≤ Fintype.card N) (cost : a^8 < 2^(Fintype.card N - 2)) :
    Target (SU N σ e) p a := natural (special_unitary e mv r) (by omega) cost

end QIso.Isolation

