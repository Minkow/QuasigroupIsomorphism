import Quasigroup.FibreReadJoint

/-! Pass through the full preimage. A representative for a projected element need not itself satisfy the row test. Translate the entire returned coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open Active FibreArchive
variable {Q : Table β} {w : Follow.Ink δ} {i : α → δ} {j : β → δ} {e : α ≃ β}
    (U : Origin D Q w i j e n k) {R : Rows D G} {J : V.Strip a}
namespace Slice
variable (s : Slice R J)

def target (y : G) := y ∈ coset s.g (groupOf s.keys) ∧ R.holds J y

theorem image_iff (y : G) : s.target y ↔
    ∃ z, s.wants U z ∧ s.project U z = s.g⁻¹ * y := by
  constructor
  · rintro ⟨p,x,rfl,h⟩
    let u := (R.B.up s.g)⁻¹ * x
    have e : R.B.proj u = s.g⁻¹ * R.B.proj x := by
      unfold u; rw [map_mul,map_inv,R.B.right]
    let v : s.domain := ⟨u,show R.B.proj u ∈ groupOf s.keys from e.symm ▸
      (show s.g⁻¹ * R.B.proj x ∈ groupOf s.keys from p)⟩
    refine ⟨s.into U v,(s.agrees U _).mpr ?_,e⟩
    change D.B.ok (R.r * R.B.incl (R.B.up s.g) * R.B.incl ((R.B.up s.g)⁻¹*x)) J
    rwa [mul_assoc,←map_mul,mul_inv_cancel_left]
  rintro ⟨z,h,e⟩
  obtain ⟨x,rfl⟩ := (s.pair U).rangeRestrict_surjective z
  have v : R.B.proj x.val = s.g⁻¹*y := e
  have q : R.B.proj x.val ∈ groupOf s.keys := x.property
  refine ⟨show s.g⁻¹*y ∈ groupOf s.keys from v ▸ q,R.B.up s.g*x.val,?_,?_⟩
  · rw [map_mul,R.B.right,v,mul_inv_cancel_left]
  rw [map_mul,←mul_assoc]
  exact (s.agrees U x).mp h

variable {N : ℕ}

def answer (A : Access (s.Joint U) N c ε) (m : Room α N) :
    Answer s.target (N+3) N c ε := by
  letI : Fintype β := Fintype.ofEquiv α e
  let z := solve P Q w i j (V.row J.val) (s.action U) (s.tail U) (s.list U) A m (s.all U)
  refine ⟨Records.shift s.g (Sims.push (s.project U) z.state),?_,z.spent,z.paid⟩
  intro g
  rw [Records.shift_eq,Sims.push_iff,s.image_iff U g]
  exact exists_congr fun x => and_congr_left' (z.correct x)

end Slice

end QIso.FibreRead

