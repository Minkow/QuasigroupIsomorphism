import Quasigroup.SignedProbe

/-! Move the two readings back to arbitrary distinct output positions.
No group element is required to swap whole blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K]
  {M : Type r} [AddCommGroup M] [DistribMulAction G M]
attribute [local instance] Tensor.diagonal
local notation "VV" => (V I K ⊗[ZMod p] V I K)

variable (P : Fin 6 ↪ I)
  (R : Section G (V I K ⊗[ZMod p] V I K) M)

theorem copy_scan (s : Shape K) (d : Side) (i j : I)
    {L : Set (Side × I)} (a : band K L) :
    jump s d i j 1 * scan s d j a = scan s d i a := by
  apply AddMonoidHom.ext
  intro z
  rw [prod_apply,scan_apply,jump_apply,row_self,row_opp,mul_zero,map_zero,add_zero,one_mul]
  rfl

theorem drop_scan (s : Shape K) (d e : Side) (ik : i ≠ k) (jk : j ≠ k)
    {N : Set (Side × I)} (b : band K N) :
    jump s d i j 1 * scan s e k b = 0 := by
  apply AddMonoidHom.ext
  intro z
  rw [prod_apply,scan_apply,jump_skip _ _ _ ik jk]
  rfl

variable {P R}

theorem pair_jump (R : Section G (V I K ⊗[ZMod p] V I K) M)
    (h : Levi s I G) (d e : Side) (ij : i ≠ j) (ab : a ≠ b)
    (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b) :
    Pass R (cross p (jump s d i j 1,jump s d i j 1)
      (jump s e a b 1,jump s e a b 1)) := by
  obtain ⟨g,hg⟩ := h d i j ij 1
  obtain ⟨f,hf⟩ := h e a b ab 1
  rw [←window hg,←window hf]
  apply Pass.double
  rw [window hg,window hf]
  have eq := jump_zero s d e ia ib ja jb 1 1
  exact Prod.ext eq eq

theorem transfer (h : Levi s I G) {D : AddSubgroup M}
    {L N : Set (Side × I)} {x : band K L} {y : band K N}
    (out : i ≠ j) (l : ∀ t, i ≠ P t) (r : ∀ t, j ≠ P t)
    (ready : Captured R D (scan s d (P 2) x,scan s d (P 2) x)
      (scan s e (P 5) y,scan s e (P 5) y)) :
    Captured R D (scan s d i x,scan s d i x) (scan s e j y,scan s e j y) := by
  have a : P 2 ≠ P 5 := P.injective.ne (by decide)
  have op := pair_jump R h d e (l 2) (r 5) out (l 5) (r 2).symm a
  have z := drop_scan s d e (l 5) a y
  have t := ready.post op (Prod.ext z z)
  rw [←copy_scan s d i (P 2) x,←copy_scan s e j (P 5) y]
  exact t


end QIso.Signed
