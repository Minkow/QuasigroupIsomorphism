import Quasigroup.KernelScanRun
import Quasigroup.AlignmentReindex

/-! Recover an isomorphism between the computed image and the structural quotient which commutes on every element of the ambient subgroup. This is a correctness witness only. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C W : Type u} [Group C] [Group W]
    {b t : ℕ} {Q : Finset ℕ}
set_option maxHeartbeats 720000
variable {H : Subgroup G} {member : G → List G → Bool} {S T : List G}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
open NormalList

theorem align {J H : Subgroup G} (eq : J = H) (D : QuotientScan.Data J) (g : H →* W)
    (k : D.view.ker.map J.subtype = g.ker.map H.subtype) (s : Function.Surjective g) :
    ∃ e : D.view.range ≃* W, ∀ x : J, e (D.view.rangeRestrict x) = g (inclusion eq.le x) := by
  subst H
  have c : D.view.rangeRestrict.ker = g.ker :=
    (same_kernel D).trans (Subgroup.map_injective J.subtype_injective k)
  exact Alignment.reindex D.view.rangeRestrict_surjective s c

theorem valid_removed {J H : Subgroup G} (eq : J = H)
    (D : QuotientScan.Data J) (g : H →* W)
    (k : D.view.ker.map J.subtype = g.ker.map H.subtype)
    {R : Files J} (h : Correct D b R) (i : ℕ) :
    (groupOf (term R.rows i)).map J.subtype = (derived (removed g b) i).map H.subtype := by
  subst H
  rw [h.series.groups,removed,same_kernel,Subgroup.map_injective J.subtype_injective k]

end QIso.KernelScan

