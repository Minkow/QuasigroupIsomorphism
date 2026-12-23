import Quasigroup.PerRowLift
import Quasigroup.ShiftGenerators

/-! One row interface supplies both the simple and vector leaves.
Here the source conditions are derived from the cross-table tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Factors Diagonal Consistency
universe u v w t s r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}

variable {G : Type t} [Group G] {H : Type s} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

open Gluing
variable {p : ℕ} (c : Chart p K)

def Extension.linear (D : Extension K π) (c : Chart p K) : Kernel c.E π :=
  c.kernel D.shift D.inj (by
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_range]
    exact D.fiber _)

namespace Model
variable (m : Model D B A) [Fact p.Prime]

def laws (m : Model D B A) (c : Chart p K) :
    Laws (D.linear c) (c.equations A) where
  back := B.back
  id := B.back_one
  mul := B.back_mul
  fixed x := B.back_shift D (c.encode x)
  ok := B.pass
  combine := B.together
  inv := B.reverse
  localLift g j := by
    obtain ⟨x,h⟩ := m.left_lift g j
    refine ⟨c.encode.symm x,?_⟩
    change B.pass (D.shift (c.encode (c.encode.symm x))*g) j
    rwa [c.encode.apply_symm_apply]
  rows x j := by
    change B.right (D.shift (c.encode x)) (B.back (D.shift (c.encode x)) j) ↔ _
    rw [B.back_shift,id_eq,m.kernel]
    exact (c.legal A j x).symm

def compare : Comparison (m.laws c) where
  allowed := B.target
  lifts j := by
    obtain ⟨x,h⟩ := m.pure_lift j
    refine ⟨c.encode.symm x,?_⟩
    change B.target (D.shift (c.encode (c.encode.symm x))) j
    rwa [c.encode.apply_symm_apply]
  next := B.next
  diff := B.diff

theorem same_source : (m.laws c).exactGroup = B.source := by
  ext g
  rw [Laws.mem_exact,← Laws.all]
  exact B.pass_iff g

theorem legal (g : H) : (∀ j, B.ok g j) ↔ (m.laws c).err g = (m.compare c).target :=
  (B.all_iff g).symm.trans ((m.compare c).all g)

theorem same_kernel : D.TrueKernel (m.laws c).exactGroup A :=
  (m.same_source c).symm ▸ m.true_kernel

end Model
end QIso.Glue.Active
