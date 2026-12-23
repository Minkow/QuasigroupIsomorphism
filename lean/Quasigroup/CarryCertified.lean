import Quasigroup.CarryNewKernel
import Quasigroup.CarryOrder
import Quasigroup.CarryPositions
import Quasigroup.AxisLiftEncoded

/-! The certificate attached to each nonempty partial answer retains one auxiliary register for each earlier joint edge. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {o : Sheet H K} {v : Sheet H' K'} {f g : Perm α}

def Certified (o : Sheet H K) (l : List Axis.{u}) (b : ℝ) :=
  ∀ a : Hit o, ∃ D : Cover a.group (space l).T, Cap D.silent b ∧ AxisLift.Encoded D

variable {l : List Axis.{u}}

omit [Fintype α] in
theorem Certified.restrict (c : Certified o l b) (sub : v.data.read.accepts ⊆ o.data.read.accepts)
    (ok : ∀ (a : Hit o) (d : Hit v), Cap (a.prev d sub).ker b) :
    Certified v l b := by
  intro d
  have live := sub d.base
  cases e : o.data.out with
  | none =>
    obtain ⟨_,⟨_,m,_⟩,_⟩ := live
    simp [e] at m
  | some p =>
    let a : Hit o := ⟨p.1,p.2,e⟩
    obtain ⟨D,u,enc⟩ := c a
    exact ⟨D.pull (a.prev d sub),D.pull_cap _ u (ok a d),enc.pull _⟩

theorem Certified.named (ambient : Fintype.card α ≤ n) (positive : 0 < k)
    (c : Certified o l ((k:ℝ)*Real.logb 2 n)) (sub : v.data.read.accepts ⊆ o.data.read.accepts)
    (u : Named H v) : Certified v l ((k:ℝ)*Real.logb 2 n) :=
  c.restrict sub fun a d => a.named_bound d sub u ambient positive

omit [Fintype α] in
theorem Certified.same {v : Sheet H K} (c : Certified o l b)
    (sub : v.data.read.accepts ⊆ o.data.read.accepts) : Certified v l b := by
  apply c.restrict sub
  intro a d
  have one (x : (a.prev d sub).ker) : x = 1 := by
    refine Subtype.ext (Subtype.ext (d.unique x.val.property d.group.one_mem ?_))
    exact fun _ i => a.prev_fixed d sub x _ i
  haveI : Subsingleton (a.prev d sub).ker :=
    ⟨fun x y => (one x).trans (one y).symm⟩
  exact Cap.soluble

end QIso.Carry

