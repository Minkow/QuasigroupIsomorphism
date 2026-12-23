import Quasigroup.SignedPlane
import Quasigroup.ParaLinear

/-! Two images determine a strict isometry. Fixing the opposite
vectors first forces equality on the middle subspace, then everywhere. -/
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

open Moving
variable {g r : G} {H D : Subgroup G}

def Isometry (s : Shape K) (I : Type v) [Fintype I] [DistribMulAction G (V I K)] (g : G) :=
  ∀ v w : V I K, s.form (g • v) (g • w) = s.form v w

namespace Isometry
variable (h : Isometry s I g)
include h
omit [DecidableEq I] in
theorem linear (x : K) (v : V I K) : g • (x • v) = x • (g • v) := by
  apply Frame.ext_form (s := s)
  intro z
  obtain ⟨z,rfl⟩ := MulAction.surjective g z
  rw [h,Frame.form_scale,Frame.form_scale,h]

theorem fixes {d : Side} {i : I} (e : g • atom d i (1:K) = atom d i 1) (x : K) :
    g • atom d i x = atom d i x := by
  simpa only [atom_smul,mul_one] using
    ((h.linear x (atom d i 1)).trans (congrArg (x • ·) e))

theorem reads (e : g • atom (opp d) i (1:K) = atom (opp d) i 1) (v : V I K) :
    row d i (g • v) = row d i v := by
  have eq : signal s (g • atom (opp d) i (weight s (opp d) 1)) (g • v) =
      signal s (atom (opp d) i (weight s (opp d) 1)) v := congrArg Neg.neg (h _ _)
  rwa [h.fixes e,read_as_signal,read_as_signal] at eq

theorem determines (ij : i ≠ j)
    (low : Lowers (plane K d i j) (wall K d i j) g)
    (a : g • atom (opp d) i (1:K) = atom (opp d) i 1)
    (b : g • atom (opp d) j (1:K) = atom (opp d) j 1) (v : V I K) :
    g • v = v := by
  have z (x : V I K) (hx : x ∈ wall K d i j) : g • x = x := by
    apply sub_eq_zero.mp
    exact washed_out (low.middle x hx) (by rw [map_sub,h.reads a,sub_self])
      (by rw [map_sub,h.reads b,sub_self]) ij
  have e := z _ (remainder d ij v)
  rw [smul_sub,smul_sub,h.fixes a,h.fixes b] at e
  exact sub_left_inj.mp (sub_left_inj.mp e)

end Isometry

end QIso.Signed
