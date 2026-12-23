import Quasigroup.FibreWindowHidden
import Quasigroup.FibreScaleBound

/-! The kernel retained on a root is abelian. Its contribution to the nonabelian mass is exactly zero. In the order bound only the selected coordinates occur. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open FibreScale Factors
variable [DecidableEq I] (R : Finset I) [Finite H] {O : Type u} [Group O]
    [Finite G] (σ : G →* O)

omit [Finite H] [Finite G] in
theorem abelian (x y : (S.base R).ker) : x*y = y*x := by
  obtain ⟨u,rfl⟩ := S.send_onto R x
  obtain ⟨v,rfl⟩ := S.send_onto R y
  apply Subtype.ext
  change S.proj R (S.place R u) * S.proj R (S.place R v) =
    S.proj R (S.place R v) * S.proj R (S.place R u)
  rw [←map_mul,←map_mul]
  apply congrArg (S.proj R)
  apply Subtype.ext
  exact (N.add _ _).symm.trans ((congrArg N.shift (add_comm u v)).trans (N.add _ _))

theorem mass : xi (σ.comp (S.base R)).ker ≤ xi σ.ker := by
  have t := xi_le_extension (link (S.base R) σ)
  have q : xi (link (S.base R) σ).ker = 0 := by
    apply xi_abelian
    intro x y
    apply sub_inj (S.base R) (π := σ)
    rw [map_mul,map_mul,abelian]
  rwa [q,zero_add] at t

omit [Finite H] [Finite G] in
theorem order [∀ i, Finite (E i)] {n k : ℕ} (cap : ∀ i, Nat.card (E i) ≤ n^k) :
    Nat.card (S.base R).ker ≤ n^(k*R.card) := by
  rw [S.extra,root_size,pow_mul]
  exact slice_bound _ cap

end QIso.FibreWindow

