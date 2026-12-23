import Quasigroup.WindowRunReadback

/-! A local change of labels only has to preserve equality on twice the representative length. No global injectivity or linearity of the label map is required. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
variable [AddCommGroup G] {W : Window G} {C : Finset G}
variable {U : Window G} {V : Type u} [AddCommGroup V] {X : Ω → G}

structure Agreement (W U : Window G) (r : ℕ) : Prop where
  room : 4*r ≤ W.radius
  room' : 4*r ≤ U.radius
  size : U.size = W.size
  valid : ∀ {x y}, W.size x ≤ 2*r → W.size y ≤ 2*r →
    (W.view x = W.view y ↔ U.view x = U.view y)

namespace Agreement
variable (a : Agreement W U r)
include a

theorem symm : Agreement U W r :=
  ⟨a.room',a.room,a.size.symm,fun hx hy => (a.valid (by rwa [← a.size]) (by rwa [← a.size])).symm⟩

variable (S : W.Space V r)

def transfer (a : Agreement W U r) (S : W.Space V r) : U.Space V r where
  rep := S.rep
  short x := by rw [a.size]; exact S.short x
  zero := (a.valid ((S.short _).trans (by omega)) (W.zero.le.trans (Nat.zero_le _))).mp S.zero
  plus x y := (a.valid ((S.short _).trans (by omega))
    ((W.add _ _).trans ((Nat.add_le_add (S.short x) (S.short y)).trans (by omega)))).mp
      (S.plus x y)
  unique := fun x y h => S.unique ((a.valid ((S.short x).trans (by omega))
    ((S.short y).trans (by omega))).mpr h)

theorem code_mem {x : G} (hx : W.size x ≤ 2*r) :
    W.view x ∈ S.code ↔ U.view x ∈ (a.transfer S).code := by
  rw [Space.code_iff,Space.code_iff]
  exact exists_congr fun i => a.valid ((S.short i).trans (by omega)) hx

theorem restore : a.symm.transfer (a.transfer S) = S := rfl

end Agreement

end QIso.WindowRun

