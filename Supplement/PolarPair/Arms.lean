import Supplement.PolarPair.Separation
import Supplement.PolarPair.Split

/-!
# Elementary factors of the shifted generator
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

variable {m : 16 ≤ n} {s : ℕ}
namespace Packet
variable (B : Packet C m)
open BlockTest

theorem arm (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (u : linear C A ∈ H) (x : B.joined ∈ H) (s : ℕ) {a b : Fin 16}
    (r : (0 : Fin 16).val + s = a.val) (q : (1 : Fin 16).val + s = b.val) (d : a ≠ b) :
    ∃ c : K, c ≠ 0 ∧
      linear C (move K (apart m d) c) * rotateBy C A s B.matrix ∈ H := by
  have l := shift_mem u x s
  rw [joined,map_mul] at l
  obtain ⟨e,t⟩ := weight_power w s
  have v : rotateBy C A s (linear C (move K (first_edge m) 1)) =
      linear C (MulAut.conj (A^s) (move K (first_edge m) 1)) := by
    rw [rotateBy,MulAut.conj_apply,MulAut.conj_apply,map_mul,map_mul,map_inv]
  rw [v,LinearPair.conjugate room t] at l
  simp only [position m r,position m q] at l
  exact ⟨_,div_ne_zero (mul_ne_zero (e (site m 0)).ne_zero one_ne_zero) (e (site m 1)).ne_zero,l⟩

theorem small (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (t : s ≤ 2) {a b : Fin 16} (r : a.val ≤ 3) (q : b.val ≤ 3) (d : a ≠ b) (c : K) :
    Commute (rotateBy C A s B.matrix) (linear C (move K (apart m d) c)) :=
  B.clear w (by omega) r q (Or.inl t) (apart m d) c

theorem jump3 (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (u : linear C A ∈ H) (x : B.joined ∈ H) :
    ∃ c : K, c ≠ 0 ∧
      linear C (move K (apart m (by decide : (0 : Fin 16) ≠ 3)) c) ∈ H := by
  have d : (0 : Fin 16) ≠ 1 := by decide
  have e : (1 : Fin 16) ≠ 2 := by decide
  have q : (2 : Fin 16) ≠ 3 := by decide
  obtain ⟨a,na,p⟩ := B.arm w u x 0 (by decide) (by decide) d
  obtain ⟨b,nb,r⟩ := B.arm w u x 1 (by decide) (by decide) e
  obtain ⟨c,nc,t⟩ := B.arm w u x 2 (by decide) (by decide) q
  have z := closed (closed p r) t
  have l := (B.lowers w (by decide : 0 ≤ 2)).triple
    (B.lowers w (by decide : 1 ≤ 2)) (B.lowers w (by decide : 2 ≤ 2))
  rw [triple_split
    (B.small w (by decide : 0 ≤ 2) (by decide) (by decide) d a)
    (B.small w (by decide) (by decide) (by decide) e b)
    (B.small w (by decide) (by decide) (by decide) q c)
    (B.small w (by decide : 1 ≤ 2) (by decide) (by decide) d a)
    (B.small w (by decide) (by decide) (by decide) e b)
    (B.small w (by decide) (by decide) (by decide) q c)
    (B.small w (by decide : 2 ≤ 2) (by decide) (by decide) d a)
    (B.small w (by decide) (by decide) (by decide) e b)
    (B.small w (by decide) (by decide) (by decide) q c) l,
    ←map_commutatorElement,←map_commutatorElement,
    across (apart m (by decide : (0 : Fin 16) ≠ 2)),
    across (apart m (by decide : (0 : Fin 16) ≠ 3))] at z
  exact ⟨_,mul_ne_zero (mul_ne_zero na nb) nc,z⟩

theorem jump4 (w : Weights (LinearPair.std K room) A (finRotate n) f)
    (u : linear C A ∈ H) (x : B.joined ∈ H)
    {c : K} (p : c ≠ 0) (b : linear C (move K (apart m (by decide : (0 : Fin 16) ≠ 3)) c) ∈ H) :
    ∃ a : K, a ≠ 0 ∧
      linear C (move K (apart m (by decide : (0 : Fin 16) ≠ 4)) a) ∈ H := by
  have d : (3 : Fin 16) ≠ 4 := by decide
  obtain ⟨a,nz,t⟩ := B.arm w u x 3 (by decide) (by decide) d
  have l := B.clear w (by decide : 3 ≤ 3) (by change 0 ≤ 3; decide)
    (by change 3 ≤ 3; decide) (Or.inr (by change (3:ℕ) ≠ 0; decide))
    (apart m (by decide : (0 : Fin 16) ≠ 3)) c
  have h := cut_right b t l.symm
  rw [←map_commutatorElement,across (apart m (by decide : (0 : Fin 16) ≠ 4))] at h
  exact ⟨_,mul_ne_zero p nz,h⟩

end Packet

end QIso.Supplement.PolarPair
