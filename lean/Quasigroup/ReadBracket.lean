import Quasigroup.LayerReading

/-! Bilinearity, skew symmetry and Jacobi after any additive reading
of the relevant layer, including characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

namespace Read

theorem right (r : Read H (i+j) f) (a : x ∈ level H i) (p : 0 < j) :
    Read H j (fun y => f ⁅x,y⁆) where
  mul {y z} b c := by
    rw [r.congr (combine a (Subgroup.mul_mem _ b c))
      (Subgroup.mul_mem _ (combine a b) (combine a c)) (bilinear a b c p),r.mul (combine a b) (combine a c)]
  kill {y} b := by
    apply r.kill
    rw [add_assoc]
    exact combine a b

theorem skew (r : Read H (i+j) f) (a : x ∈ level H i) (b : y ∈ level H j) :
    f ⁅y,x⁆ = - f ⁅x,y⁆ := by
  rw [←commutatorElement_inv,r.inv (combine a b)]

theorem left (r : Read H (i+j) f) (b : y ∈ level H j) (p : 0 < i) :
    Read H i (fun x => f ⁅x,y⁆) where
  mul {x z} a c := by
    have h := r
    rw [add_comm] at h
    rw [h.skew b (Subgroup.mul_mem _ a c),h.skew b a,h.skew b c,
      (h.right b p).mul a c,neg_add]
  kill {x} a := by
    apply r.kill
    rw [show i+j+1 = i+1+j by omega]
    exact combine a b

theorem rule (r : Read H (i+j+k) f) (a : x ∈ level H i) (b : y ∈ level H j)
    (c : z ∈ level H k) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) :
    f ⁅⁅x,y⁆,z⁆ = f ⁅x,⁅y,z⁆⁆ - f ⁅y,⁅x,z⁆⁆ := by
  have a' : ⁅x,⁅y,z⁆⁆ ∈ level H (i+j+k) := by rw [add_assoc]; exact combine a (combine b c)
  have b' : ⁅y,⁅x,z⁆⁆ ∈ level H (i+j+k) := by
    rw [add_comm i,add_assoc]; exact combine b (combine a c)
  have e := combine (combine a b) c
  rw [r.congr a' (Subgroup.mul_mem _ b' e) (jacobi a b c hi hj hk),r.mul b' e,add_sub_cancel_left]

end Read

end QIso.Weighted
