import Quasigroup.PrefixPool

/-! A single rule for all final predicates, including fixed prefixes.
The index selects lengths and thresholds. The truth sets themselves
can vary with the old closure at every round. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Prefix
universe v w
variable {X : Type v} [DecidableEq X] [Fintype X] {A : Finset X}
    {I : Type w} [Fintype I] {C s : ℕ}

structure Catalogue (A : Finset X) (I : Type w) where
  u : I → ℕ
  l : I → ℕ
  check : Rows X → I → List (↥A) → List (↥A) → Prop

namespace Catalogue
variable (J : Catalogue A I) (C s : ℕ) (F : Rows X)

abbrev Index (A : Finset X) (I : Type w) := I × List (↥A) × List (↥A)

def field (d : Index A I) : Finset (↥A) :=
  univ.filter fun a => live C (J.u d.1) (J.check F d.1 d.2.1)
    (J.l d.1 - (d.2.2.length+1)) (a::d.2.2)

def allowed (d : Index A I) (S : Finset X) :=
  d.2.1.length = J.u d.1 ∧ d.2.2.length < J.l d.1 ∧
    (d.2.2.toFinset ∪ d.2.1.toFinset).image Subtype.val = S

def collect (d : Index A I) (S : Finset X) :=
  J.allowed d S ∧ C^(J.u d.1+d.2.2.length+1)*(J.field C F d).card < A.card

def sources (A S : Finset X) (s : ℕ) (I : Type w) [Fintype I] :=
  let B := lists (pool A S) s
  (univ : Finset I) ×ˢ B ×ˢ B

def extras (S : Finset X) : Finset (Finset X) :=
  ((sources A S s I).filter (fun d => J.collect C F d S)).image
    (fun d => (J.field C F d).image Subtype.val)

def machine (zero : X) (thirds : X → X → Finset X) : Updates X :=
  ⟨zero,thirds,J.extras C s⟩

omit [Fintype X] in
theorem count (hc : 2 ≤ C) (hs : 1 ≤ s) (formats : Fintype.card I ≤ (C*s)^(3*s))
    (S : Finset X) (small : S.card ≤ s) : (J.extras C s F S).card ≤ (C*s)^(5*s) := by
  have e : (pool A S).card + 1 ≤ C*s := by
    have := pool_bound A S
    have := Nat.mul_le_mul_right s hc
    omega
  have h := (lists_bound (pool A S) s).trans (Nat.pow_le_pow_left e s)
  apply card_image_le.trans
  apply (card_filter_le _ _).trans
  unfold sources
  simp only [card_product,card_univ]
  exact (Nat.mul_le_mul formats (Nat.mul_le_mul h h)).trans_eq (by
    rw [← pow_add,← pow_add,show 3*s+(s+s) = 5*s by omega])

def gaps : Prop :=
  ∀ d : Index A I, d.2.1.length = J.u d.1 → d.2.2.length < J.l d.1 →
    Gap A.card C (J.u d.1+d.2.2.length) (J.field C F d).card

variable {J C s F}

omit [Fintype X] in
theorem cost (gap : J.gaps C F) (hc : 0 < C) (arity : ∀ i, J.u i + J.l i ≤ s)
    (S : Finset X) (T : Finset X) (h : T ∈ J.extras C s F S) :
    T.card ≤ C^(s+1) := by
  obtain ⟨d,hd,rfl⟩ := mem_image.mp h
  obtain ⟨⟨u,l,_⟩,narrow⟩ := (mem_filter.mp hd).2
  have low := (gap d u l).resolve_right narrow.not_ge
  exact card_image_le.trans (low.trans (Nat.pow_le_pow_right hc
    (by have := arity d.1; omega)))

omit [Fintype X] in
theorem source (arity : ∀ i, J.u i + J.l i ≤ s)
    {d : Index A I} {S : Finset X} (h : J.allowed d S) : d ∈ sources A S s I := by
  obtain ⟨p,q,h⟩ := h
  have le := arity d.1
  rw [image_union] at h
  exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
    ⟨in_pool (by omega) (by rw [← h]; exact subset_union_right),
      in_pool (by omega) (by rw [← h]; exact subset_union_left)⟩⟩

end Catalogue
end QIso.Geometry
