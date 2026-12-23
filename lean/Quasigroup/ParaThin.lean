import Quasigroup.ParaDet

/-! Inside the half stabilizer fix a hyperplane pointwise and act
trivially on the remaining one-dimensional quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

structure Thin (a : I) (g : G) : Prop where
  fixed : ∀ y : I → K, y a = 0 → g • (y,(0 : I → K)) = (y,0)
  step : ∀ x : I → K, ∃ y : I → K, y a = 0 ∧ g • (x,(0 : I → K)) = (x,0) + (y,0)

def thin (G : Type w) [Group G] (K : Type u) [Field K] [DistribMulAction G (V I K)]
    (a : I) : Subgroup G where
  carrier := {g | Thin (K := K) a g}
  one_mem' := ⟨fun _ _ => one_smul _ _,fun x =>
    ⟨0,rfl,by rw [one_smul]; simp⟩⟩
  mul_mem' {g h} m n := by
    change Thin (K := K) a g at m
    change Thin (K := K) a h at n
    constructor
    · intro y z
      rw [MulAction.mul_smul,n.fixed y z,m.fixed y z]
    intro x
    obtain ⟨y,e,f⟩ := m.step x
    obtain ⟨z,c,d⟩ := n.step x
    refine ⟨y+z,by rw [Pi.add_apply,e,c,zero_add],?_⟩
    rw [MulAction.mul_smul,d,smul_add,m.fixed z c,f,add_assoc]
    simp
  inv_mem' {g} m := by
    change Thin (K := K) a g at m
    constructor
    · intro y z
      exact inv_smul_eq_iff.mpr (m.fixed y z).symm
    intro x
    obtain ⟨y,e,f⟩ := m.step x
    refine ⟨-y,by rw [Pi.neg_apply,e,neg_zero],?_⟩
    apply inv_smul_eq_iff.mpr
    rw [smul_add,f,m.fixed _ (by rw [Pi.neg_apply,e,neg_zero]),add_assoc]
    simp

namespace Frame
variable (B : Frame (I := I) s G) (a : I)

theorem thin_radical {X : Matrix I I K} (m : s.Good X) : B.radical X ∈ thin G K a := by
  have e (x : I → K) : B.radical X • (x,(0 : I → K)) = (x,0) := by
    rw [B.effect m,up_apply,mulVec_zero,add_zero]
  exact ⟨fun x _ => e x,fun x => ⟨0,rfl,by rw [e]; simp⟩⟩

theorem thin_move (ne : i ≠ a) : B.levi (BlockTest.move K ne 1) ∈ thin G K a := by
  have f (x : I → K) :
      B.levi (BlockTest.move K ne 1) • (x,(0 : I → K)) = (x + Pi.single i (x a),0) := by
    rw [B.position]
    change (transvection i a (1:K) *ᵥ x,_) = _
    rw [transvection,add_mulVec,one_mulVec,single_mulVec,one_mul]
    rfl
  constructor
  · intro y z
    rw [f,z,Pi.single_zero,add_zero]
  intro x
  exact ⟨Pi.single i (x a),Pi.single_eq_of_ne ne.symm _,by rw [f]; simp⟩

end Frame

end QIso.Parabolic
