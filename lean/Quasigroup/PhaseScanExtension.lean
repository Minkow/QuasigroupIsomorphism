import Quasigroup.PhaseScanMinimum
import Quasigroup.PhaseScanModular

/-! One short congruence contains every legal extension. The return point need not be the chosen base point. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

variable {g : G}

def extend (g : G) (x : X) (S : List G) (p : ℕ × X) (L : List (ZMod n)) :=
  let f := values x S L
  (possible p.1 (f (g^p.1 • p.2) - f p.2)).image (fun a => a::L)

omit [NeZero n] in
theorem extend_size (p : ℕ × X) : (extend g x S p L).card ≤ p.1 :=
  Finset.card_image_le.trans (possible_size _ _)

omit [NeZero n] [DecidableEq X] [Fintype X] in
theorem power_eq {a : ZMod n} {f : X → ZMod n} (h : Compatible x (g::S) (a::L) f)
    {y : X} (hy : y ∈ orbit S x) (i : ℕ) : f (g^i • y) = i • a + f y := by
  have h1 : g ∈ groupOf (g::S) := subset_closure (List.mem_cons_self ..)
  induction i with
  | zero => simp
  | succ i ih =>
    have v := h (g,Multiplicative.ofAdd a) (List.mem_cons_self ..) _
      (step ((groupOf _).pow_mem h1 i) (enter hy))
    change f (g • g^i • y) = a + f (g^i • y) at v
    rw [pow_succ',mul_smul,v,ih,add_smul,one_smul]
    abel

theorem extension {a : ZMod n} (h : Fits x (g::S) (a::L)) {p : ℕ × X}
    (u : First g S x p) : a::L ∈ extend g x S p L := by
  obtain ⟨e,f,v⟩ := h
  have t : Compatible x S L f := fun q m y hy => v q (List.mem_cons_of_mem _ m) y (enter hy)
  refine Finset.mem_image.mpr ⟨a,possible_complete u.pos ?_,rfl⟩
  rw [t.agree (Nat.succ.inj e) u.hit.2,t.agree (Nat.succ.inj e) u.hit.1,power_eq v u.hit.1]
  abel

end QIso.PhaseScan

