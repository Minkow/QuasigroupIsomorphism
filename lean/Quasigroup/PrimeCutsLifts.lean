import Quasigroup.PrimeCutsSizes
import Quasigroup.HyperbolicClosed

/-! Produce the four-site tests even when the covering map in the orthogonal case has a nontrivial kernel. The only lifting step uses the central closedness of the special linear subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Trim Parabolic Hyperbolic Matrix
variable {Y : Type u} [Group Y] {K : Type u} [Field K] {s : Shape K}
  {p n m : ℕ}

variable [Finite K] [Fact p.Prime] [CharP K p] (law : Multipliers.{u})
  (dim : n = 4*m) (large : 18 ≤ n) (threshold : a^8 < 2^(n-2))
  (ratio : a*10 ≤ m^2*b)
include law dim large threshold ratio

theorem linear_lift : Nonempty (Lift (SpecialLinearGroup (Fin n) K) p a b) := by
  let Y := SpecialLinearGroup (Fin n) K
  have h : 9 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  have t : Fintype.card (Fin n) = 4*m := by rwa [Fintype.card_fin]
  have q := Ordinary.perfect_sl h K
  have u : Closed Y := law.linear K n large
  have c : Central (MonoidHom.id Y).ker := by rw [MonoidHom.ker_id]; exact central_iff.mpr bot_le
  have r : Nat.card (MonoidHom.id Y).ker ≤ 2 := by rw [MonoidHom.ker_id,card_bot]; decide
  let D : Double Y := ⟨Y,MonoidHom.id Y,Function.surjective_id,c,r,q,u⟩
  refine ⟨⟨D,⟨?_⟩⟩⟩
  exact Cover.Factor.linear q u t (by omega) (dim ▸ threshold) ratio
    (MonoidHom.id Y) Function.surjective_id

theorem form_lift (h : Standard s) : Nonempty (Lift (elementaryGroup s (Fin n)) p a b) := by
  let E := elementaryGroup s (Fin n)
  haveI : Finite (Aut (Fin n) K) := finite_aut
  have t : Fintype.card (Fin n) = 4*m := by rwa [Fintype.card_fin]
  obtain ⟨D⟩ := of_two (internal_perfect s (by omega : 4 < Fintype.card (Fin n)))
    (law.split h large)
  let π := E.subtype.comp D.z
  have k : π.ker = D.z.ker := by
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,MonoidHom.comp_apply,
      map_eq_one_iff E.subtype E.subtype_injective]
  have im : π.range = E := by
    rw [MonoidHom.range_comp,MonoidHom.range_eq_top.mpr D.onto,← MonoidHom.range_eq_map,range_subtype]
  refine ⟨⟨D,?_⟩⟩
  exact central_factor (π := π) t (by omega) (dim ▸ threshold) ratio (sign h)
    (by rw [k]; exact D.central) im D.perfect D.closed (law.linear K n large)

end QIso.PrimeCuts

