import Quasigroup.Dual
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Support of transposed differences (§7)

Each coordinate may be a different vector space. The support bound
holds uniformly for all functionals sharing a given set of coordinates.
This uniformity, which does not follow from an individual sparsity
bound, permits a single detected kernel to be used.
-/
set_option autoImplicit false
noncomputable section
namespace QIso.Gluing
open Finset Module
universe u v w
variable {k : Type u} [Field k] {I : Type v} [DecidableEq I] {E : I → Type w}
  [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]

abbrev Space (E : I → Type w) := (i : I) → E i

def Based (S : Finset I) (l : Dual k (Space E)) : Prop :=
  ∀ x, (∀ i ∈ S, x i = 0) → l x = 0

def atSlot (k : Type u) [Field k] (E : I → Type w)
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] (i : I) :
    Dual k (Space E) →ₗ[k] Dual k (E i) :=
  (LinearMap.single k E i).dualMap

def onSlot (k : Type u) [Field k] (E : I → Type w)
    [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] (i : I) :
    Dual k (E i) →ₗ[k] Dual k (Space E) :=
  (LinearMap.proj i).dualMap

@[simp] theorem at_apply (i : I) (l : Dual k (Space E)) (x : E i) :
    atSlot k E i l x = l (Pi.single i x) := rfl

omit [DecidableEq I] in
@[simp] theorem on_apply (i : I) (l : Dual k (E i)) (x : Space E) :
    onSlot k E i l x = l (x i) := rfl

theorem Based.outside {S : Finset I} {l : Dual k (Space E)} (h : Based S l)
    {i : I} (hi : i ∉ S) : atSlot k E i l = 0 := by
  ext x
  apply h
  intro j hj
  exact Pi.single_eq_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) x

omit [DecidableEq I] in
theorem Based.weaken {S U : Finset I} {l : Dual k (Space E)}
    (h : Based S l) (sub : S ⊆ U) : Based U l :=
  fun x hx => h x fun i hi => hx i (sub hi)

omit [DecidableEq I] in
theorem one_slot (i : I) (l : Dual k (E i)) : Based {i} (onSlot k E i l) := by
  intro x hx
  rw [on_apply, hx i (mem_singleton_self _), map_zero]

section Finitary
variable [Fintype I]

theorem sum_singles (x : Space E) : ∑ i, Pi.single i (x i) = x := by
  funext j
  rw [Finset.sum_apply, Fintype.sum_eq_single j]
  · exact Pi.single_eq_same _ _
  · intro i hi
    exact Pi.single_eq_of_ne (Ne.symm hi) _

theorem dual_parts (l : Dual k (Space E)) :
    (∑ i, onSlot k E i (atSlot k E i l)) = l := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  simp only [on_apply, at_apply]
  rw [← map_sum, sum_singles]

theorem based_of_outside {S : Finset I} {l : Dual k (Space E)}
    (h : ∀ i, i ∉ S → atSlot k E i l = 0) : Based S l := by
  intro x hx
  calc
    l x = l (∑ i, Pi.single i (x i)) := by rw [sum_singles]
    _ = 0 := by
      rw [map_sum]
      apply sum_eq_zero
      intro i _
      change atSlot k E i l (x i) = 0
      by_cases hi : i ∈ S
      · rw [hx _ hi, map_zero]
      · rw [h i hi, LinearMap.zero_apply]

end Finitary

/-- The i-th output coordinate of a lifted group element depends
linearly on a single input coordinate. -/
def BlockMap (f : Space E →ₗ[k] Space E) (p : I → I) : Prop :=
  ∀ x i, x (p i) = 0 → f x i = 0

def diff (f : Space E →ₗ[k] Space E) : Space E →ₗ[k] Space E :=
  f - LinearMap.id

def spread (S : Finset I) (p : I → I) : Finset I := S ∪ S.image p

theorem spread_size (S : Finset I) (p : I → I) : (spread S p).card ≤ 2*S.card := by
  have h1 := card_union_le S (S.image p)
  have h2 : (S.image p).card ≤ S.card := card_image_le
  unfold spread
  omega

theorem diff_based {f : Space E →ₗ[k] Space E} {p : I → I} (hf : BlockMap f p)
    {S : Finset I} {l : Dual k (Space E)} (hl : Based S l) :
    Based (spread S p) ((diff f).dualMap l) := by
  intro x hx
  apply hl
  intro i hi
  have a := hx i (mem_union_left _ hi)
  have b := hx (p i) (mem_union_right _ (mem_image_of_mem p hi))
  simp [diff, hf x i b, a]

def triple (f g h : Space E →ₗ[k] Space E) :=
  (diff f).comp ((diff g).comp (diff h))

def spread3 (S : Finset I) (p q r : I → I) :=
  spread (spread (spread S p) q) r

theorem spread3_size (S : Finset I) (p q r : I → I) :
    (spread3 S p q r).card ≤ 8*S.card := by
  unfold spread3
  have h1 := spread_size S p
  have h2 := spread_size (spread S p) q
  have h3 := spread_size (spread (spread S p) q) r
  omega

theorem triple_based {f g h : Space E →ₗ[k] Space E} {p q r : I → I}
    (hf : BlockMap f p) (hg : BlockMap g q) (hh : BlockMap h r)
    {S : Finset I} {l : Dual k (Space E)} (hl : Based S l) :
    Based (spread3 S p q r) ((triple f g h).dualMap l) :=
  diff_based hh (diff_based hg (diff_based hf hl))

/-- The good coordinates contribute nothing. Only the same eight
images of the extra roots are needed for all rows. -/
theorem good_removed {f g h : Space E →ₗ[k] Space E} {p q r : I → I}
    (hf : BlockMap f p) (hg : BlockMap g q) (hh : BlockMap h r)
    {G S : Finset I} (killed : ∀ x i, i ∈ G → triple f g h x i = 0)
    {l : Dual k (Space E)} (hl : Based (G ∪ S) l) :
    Based (spread3 S p q r) ((triple f g h).dualMap l) := by
  intro x hx
  apply hl
  intro i hi
  rcases mem_union.mp hi with good | extra
  · exact killed x i good
  · have step {U : Finset I} {a : Space E →ₗ[k] Space E} {b : I → I}
        (ha : BlockMap a b) (z : Space E) (zero : ∀ j ∈ spread U b, z j = 0) :
        ∀ j ∈ U, diff a z j = 0 := by
      intro j hj
      have h1 := zero j (mem_union_left _ hj)
      have h2 := zero (b j) (mem_union_right _ (mem_image_of_mem _ hj))
      simp [diff, ha z j h2, h1]
    exact step hf _ (step hg _ (step hh x hx)) i extra

end QIso.Gluing
