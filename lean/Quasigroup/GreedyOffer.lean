import Quasigroup.GreedyExtend
import Quasigroup.GreedyJoin

/-! At least one trial keeps the enlarged table single-valued. The program takes the first such residue and does not inspect how it was found. -/
set_option autoImplicit false
namespace QIso.Fourier.Greedy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {n : ℕ} [NeZero n]
variable {R : Rows A n} (V : Good R)
variable [DecidableEq A] (x : A) (a : ZMod n)

def test (R : Rows A n) (x : A) (a : ZMod n) : Bool :=
  decide (∀ u ∈ join R x a, u.1 = 0 → u.2 = 0)

theorem test_iff : test R x a = true ↔ Single (join R x a) := by
  rw [test,decide_eq_true_eq]
  rfl

def residues (n : ℕ) : List (ZMod n) :=
  (List.finRange n).map fun i => (i.val:ZMod n)

theorem covers (a : ZMod n) : a ∈ residues n :=
  List.mem_map.mpr ⟨⟨a.val,a.val_lt⟩,List.mem_finRange _,ZMod.natCast_zmod_val a⟩

theorem count (n : ℕ) : (residues n).length = n := by
  rw [residues,List.length_map,List.length_finRange]

def choose (R : Rows A n) (x : A) := ((residues n).find? (test R x)).getD 0

theorem witness {f : A →+ ZMod n} (v : Extends f R) : test R x (f x) = true := by
  apply (test_iff _ _).mpr
  intro u h z
  obtain ⟨c,_,e⟩ := mem_biUnion.mp h
  obtain ⟨y,s,rfl⟩ := mem_image.mp e
  change y.1 + c.val • x = 0 at z
  change y.2 + c.val • (f x) = 0
  rw [← v y s,← map_nsmul,← map_add,z,map_zero]

variable [Fintype A] [Module (ZMod n) A]
include V

theorem choose_ok : Good (join R x (choose R x)) := by
  refine ⟨enlarge _ _ V.toClosed,(test_iff _ _).mp ?_⟩
  unfold choose
  cases e : (residues n).find? (test R x) with
  | some a => exact List.find?_some e
  | none =>
    obtain ⟨f,p⟩ := V.full
    exact (List.find?_eq_none.mp e _ (covers (f x)) (witness x p)).elim

end QIso.Fourier.Greedy

