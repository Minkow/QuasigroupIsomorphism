import Quasigroup.ShortSupports

/-! Exact root size and upper bounds for the abbreviated comparisons.
The order of a root is the order of the primal coordinate block. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Finset Module
universe u v w x y
variable {k : Type u} [Field k] {I : Type v} {J : Type w}
    {E : I → Type x} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    {D : J → Type y} [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)]
    {strip : J → Finset I} {a c n m : ℕ}

def root (k : Type u) [Field k] (E : I → Type x)
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] (U : Finset I) :=
  {l : Dual k (Space E) | Based U l}

def rootEquiv (k : Type u) [Field k] (E : I → Type x)
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] (U : Finset I) :
    Dual k (Slice E U) ≃ ↥(root k E U) := by
  let f : Dual k (Slice E U) → ↥(root k E U) := fun l =>
    ⟨(read k E U).dualMap l,fun x hx => by
      change l (read k E U x) = 0
      rw [show read k E U x = 0 from funext fun i => hx i.val i.property,map_zero]⟩
  apply Equiv.ofBijective f
  constructor
  · intro l t e
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := read_surj (k := k) U x
    exact DFunLike.congr_fun (congrArg Subtype.val e) y
  intro l
  obtain ⟨t,h⟩ := factors (f := read k E U) (g := l.val) (fun _ h =>
    l.property _ (fun i hi => congrFun h ⟨i,hi⟩))
  exact ⟨t,Subtype.ext (LinearMap.ext h)⟩

variable [∀ i, Finite (E i)]

theorem root_size (U : Finset I) :
    (root k E U).ncard = Nat.card (Slice E U) := by
  rw [← Nat.card_coe_set_eq,Nat.card_congr (rootEquiv k E U).symm,dual_card]

omit [∀ i, AddCommGroup (E i)] [∀ i, Finite (E i)] in
theorem slice_bound (U : Finset I) (bound : ∀ i, Nat.card (E i) ≤ n) :
    Nat.card (Slice E U) ≤ n ^ U.card := by
  rw [Slice,Nat.card_pi]
  exact (prod_le_pow_card _ _ _ (fun i _ => bound i.val)).trans_eq (by simp)

theorem roots_bound (U : Finset I) (limit : U.card ≤ 8*a)
    (pos : 0 < n) (bound : ∀ i, Nat.card (E i) ≤ n ^ c) :
    (root k E U).ncard ≤ n^(8*c*a) := by
  rw [root_size]
  refine (slice_bound U bound).trans ?_
  rw [← pow_mul,show 8*c*a = c*(8*a) by ring]
  exact Nat.pow_le_pow_right pos (Nat.mul_le_mul_left c limit)

namespace Rows
variable (L : Rows k E strip)

theorem quotient_size (j : J) (limit : (strip j).card ≤ a)
    (pos : 0 < n) (bound : ∀ i, Nat.card (E i) ≤ n ^ c) :
    Nat.card (L.D j) ≤ n^(c*a) := by
  refine (Nat.card_le_card_of_surjective _ (L.legal j).mkQ_surjective).trans
    ((slice_bound _ bound).trans ?_)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right pos (Nat.mul_le_mul_left c limit)

theorem lambda_size [Fintype J] (limit : ∀ j, (strip j).card ≤ a)
    (pos : 0 < n) (bound : ∀ i, Nat.card (E i) ≤ n ^ c) :
    (sparse k L.D (8*(1+a))).ncard ≤ (Nat.card J*n^(c*a)+1)^(8*(1+a)) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  exact sparse_size k (fun j => L.quotient_size j (limit j) pos bound) _

theorem listed_size [Fintype J] (limit : ∀ j, (strip j).card ≤ a)
    (pos : 0 < n) (bound : ∀ i, Nat.card (E i) ≤ n ^ c) (U : Finset I) :
    (listed L.boundary a U).ncard ≤ (Nat.card J*n^(c*a)+1)^(8*(1+a)) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  have fin := Finite.of_equiv _ (dualEquiv k (Space L.D)).toEquiv
  have sub : listed L.boundary a U ⊆ sparse k L.D (8*(1+a)) := fun _ h => h.1
  exact (Set.ncard_le_ncard sub).trans (L.lambda_size limit pos bound)

end Rows
end QIso.Gluing
