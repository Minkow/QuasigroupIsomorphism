import Quasigroup.FibreArchiveQuotient
import Quasigroup.FibreArchiveRestriction

/-! Maintain the original row predicate under a translated subgroup and a quotient. Position permutations refer to the subgroup part. The left representative is used only for the cross-table test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArchive
open Short Schreier Glue Glue.Active Glue.Family
universe u
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
open FibreDrive FibrePass

structure Source (D C : Call V a b O) where
  B : Cover D.H C.H
  r : D.H
  rows : ∀ y j, C.B.ok y j ↔ ∃ x, B.proj x = y ∧ D.B.ok (r * B.incl x) j
  perm : ∀ x, C.B.perm (B.proj x) = D.B.perm (B.incl x)
  base : ∀ x, C.σ (C.proj (B.proj x)) = D.σ (D.proj (B.incl x))

namespace Source
variable (p : Source D C)

def start (D : Call V a b O) : Source D D where
  B := Cover.identity D.H
  r := 1
  rows y j := by
    change D.B.ok y j ↔ ∃ x, x = y ∧ D.B.ok (1*x) j
    simp
  perm _ := rfl
  base _ := rfl

def shift (g : C.H) := p.r * p.B.incl (p.B.up g)

theorem below (g : C.H) (W : Subgroup C.H) (y : W) (j : V.Strip a) :
    C.B.ok (g*y.val) j ↔ ∃ x, (p.B.below W).proj x = y ∧
      D.B.ok (p.shift g * (p.B.below W).incl x) j := by
  rw [p.rows]
  constructor
  · rintro ⟨x,h,q⟩
    let v := (p.B.up g)⁻¹ * x
    have e : p.B.proj v = y.val := by unfold v; rw [map_mul,map_inv,p.B.right,h,inv_mul_cancel_left]
    have w : v ∈ W.comap p.B.proj := by
      change p.B.proj v ∈ W
      rw [e]
      exact y.property
    refine ⟨⟨v,w⟩,Subtype.ext e,?_⟩
    change D.B.ok (p.r * p.B.incl (p.B.up g) * p.B.incl ((p.B.up g)⁻¹ * x)) j
    rwa [mul_assoc,←map_mul,mul_inv_cancel_left]
  rintro ⟨x,e,t⟩
  have h : p.B.proj x.val = y.val := congrArg (fun u : W => u.val) e
  exact ⟨p.B.up g * x.val,by rw [map_mul,p.B.right,h],
    by rw [map_mul,←mul_assoc]; exact t⟩

end Source

end QIso.FibreArchive

