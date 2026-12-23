import Quasigroup.PrimeCutsStart
import Quasigroup.PrimeCutsWeight
import Quasigroup.PrimeCutsOrder

/-! Apply the pullback theorem after discarding vacuous characteristics. The action supplying membership tests and the positions carrying the two colors have independent degrees. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

variable {d z L A : ℕ}

open Carry Wiring ExplicitPosition
variable {k h W : ℕ}

variable (P : Parameters c d z L A) (R : Space d z L A W)
  (E : ∀ i, (D i).Answer (rankCut d z))
open Short Schreier Glue Shifts Wiring.Copies
variable [Finite G] (T : Board G) (Y : Type v) [MulAction G Y]
  [Finite Y] [DecidableEq Y] {H : ℕ}

def Certified (Q : Finset ℕ) (d z L A W m : ℕ) : Prop :=
  ∃ (V : List Y) (S : List G) (E : ∀ i, (D i).Answer (rankCut d z))
    (U : Program D E T V S m (L := L) (A := A) W Q),
      V.length = Nat.card Y ∧ S.length ≤ A*d^2 ∧
      Tested D E T V S m Q U ∧ Run.Spec T (2^(2*L*d^2/z)) (A*d^2)
        (U.branches U.reference) (U.result U.reference).val

variable {D}

theorem accept [FaithfulSMul G Y] (facts : PrimitiveInput.{u} c)
    (p : Parameters c d z L A) (r : Space d z L A W)
    (v : volume D ≤ 2^(L*d)) (size : Nat.card G ≤ 2^(A*d^2))
    {Q : Finset ℕ} {m : ℕ} (y : Nat.card Y ≤ m) (mp : Separation.Cap Q m)
    (k : T.weight (Q.card*m) ≤ 2^(W*d))
    (feasible : ∀ F : ∀ i, (D i).Answer (rankCut d z),
      Feasible (J := row D F) (C := component D F) (board D F) Q (A*d^2) (allowance A z)) :
    Certified D T Y Q d z L A W m := by
  obtain ⟨V,b,n⟩ := seed (G := G) (Y := Y)
  obtain ⟨S,g⟩ := initial (G := G)
  obtain ⟨U,_,gen,h⟩ := shorten V S b g size
  obtain ⟨E,B,sum,ans⟩ := default_run D p r T V U m Q v b y gen mp k facts feasible
  exact ⟨V,U,E,B,n,h,sum,ans⟩

theorem certified [FaithfulSMul G Y] (facts : PrimitiveInput.{u} c) (law : Multipliers.{u})
    (p : Parameters c d z L A) (r : Space d z L A (scale L H))
    (v : volume D ≤ 2^(L*d)) (e : Function.Injective (fun i => (D i).p))
    (old : IsSolvable (start D)) (size : Nat.card G ≤ 2^(A*d^2))
    (y : Nat.card Y ≤ 2^(H*d)) (t : T.degree ≤ 2^(H*d)) :
    Certified (live D) T Y (primes (live D)) d z L A (scale L H) (2^(H*d)) := by
  have f : Function.Injective (fun i => (live D i).p) := e.comp Subtype.val_injective
  have a : IsSolvable (start (live D)) := by rw [same_start]; exact old
  have k := initial_weight D T v (p.size.trans_le p.small) t
  have vol := (active_volume D).trans v
  refine accept T Y facts p r vol size y (cap (live D) _ (Nat.pow_pos (by decide))) k ?_
  intro E
  obtain ⟨Z⟩ := covers (live D) E law p.high p.separation p.ratio
  exact Assembly.feasible (assembly E vol f a size p.order Z)

end QIso.PrimeCuts

