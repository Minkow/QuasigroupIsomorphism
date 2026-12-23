import Quasigroup.TwinProfile

/-! In a coupled pair keep the first coordinate subgroup and charge
one center for imposing the lifted graph. The same axis handles both slots. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving Signed Parabolic Parabolic.Side Detection Tensor
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {p : ℕ} [Fact p.Prime] {m n L k : ℕ}
  {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  {Y : Type j} [AddCommGroup Y] [Module (ZMod p) Y]

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 620000

variable {q : ℕ} {ρ : A →* AddAut X} {σ : B →* AddAut Y}

namespace Profile
variable (F : Profile.{v,t,i} p ρ m q k) (H : Profile.{w,j,i} p σ m q k)
  [Finite G] [Finite A] [Finite B] (T : Pair G A B)
  [DistribMulAction G X] [DistribMulAction G Y]
  (a : Through T.x ρ) (b : Through T.y σ)

variable (proper : ¬ (F.pair H T).Full)
  (d : F.Transport H ((F.pair H T).graph F.quasi H.quasi proper))

omit [DistribMulAction G X] [DistribMulAction G Y] in
theorem compatible : (F.pair H T).Aligned d.e :=
  (F.pair H T).align F.quasi H.quasi proper d.lifts

def diagonal : Step G F.U (q*q*(k*k)) :=
  (F.cut H T).chain (((F.compatible H T proper d).step F.quasi H.small).chain
    (Step.inside _ F.bound))

omit [DistribMulAction G X] [DistribMulAction G Y] in
theorem diag_read (g : F.U) :
    T.x ((F.diagonal H T proper d).fn g) = g.val.val ∧
    T.y ((F.diagonal H T proper d).fn g) = (d.e g.val).val := by
  have w := (F.compatible H T proper d).read F.quasi H.small g.val
  exact ⟨congrArg Subtype.val w.1,congrArg Subtype.val w.2⟩

def aligned : Exhibit.{u,t,i,j} p G X Y m (q*q*(k*k)) := by
  refine (F.diagonal H T proper d).together F.gen F.slot d.slot ?_ ?_
  · intro g v
    rw [a,(F.diag_read H T proper d g).1]
    rfl
  intro g v
  rw [b,(F.diag_read H T proper d g).2]
  rfl

theorem aligned_size : (F.aligned H T a b proper d).s.length = F.gen.list.length :=
  List.length_map _

end Profile

end QIso.Twins
