import Mathlib.Tactic.Abel
import Quasigroup.CyclicSpace
import Mathlib.Data.Finset.Prod

/-! Find a balanced invariant subspace without a composition series.
Keep one already balanced space, or add two subspaces each smaller
than the lower cutoff. The comparisons are integer cardinal tests. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Schreier Short
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  [DecidableEq V] (S : List G)

def plus (A B : Finset V) : Finset V := (A ×ˢ B).image fun z => z.1 + z.2

theorem sum_mem {A B : Finset V} {v : V} :
    v ∈ plus A B ↔ ∃ a ∈ A, ∃ b ∈ B, a+b = v := by
  simp [plus,Finset.mem_image,and_assoc]

theorem sum_size (A B : Finset V) : (plus A B).card ≤ A.card * B.card :=
  Finset.card_image_le.trans (Finset.card_product _ _).le

theorem join_closed {A B : Finset V} (a : Closed S A) (b : Closed S B) :
    Closed S (plus A B) := by
  refine ⟨sum_mem.mpr ⟨_,a.zero,_,b.zero,zero_add _⟩,?_,?_⟩
  · intro x hx y hy
    obtain ⟨u,hu,v,hv,rfl⟩ := sum_mem.mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := sum_mem.mp hy
    exact sum_mem.mpr ⟨_,a.sub _ hu _ hc,_,b.sub _ hv _ hd,by abel⟩
  intro g hg x hx
  obtain ⟨u,hu,v,hv,rfl⟩ := sum_mem.mp hx
  exact sum_mem.mpr ⟨_,a.act _ hg _ hu,_,b.act _ hg _ hv,(smul_add _ _ _).symm⟩

def update (n : ℕ) (A B : Finset V) : Finset V :=
  if n ≤ A.card^4 then A else
  if n^3 < B.card^4 then A else
  if n ≤ B.card^4 then B else plus A B

theorem preserves {n : ℕ} {A B : Finset V} (a : Closed S A) (b : Closed S B) :
    Closed S (update n A B) := by
  unfold update
  split
  · exact a
  split
  · exact a
  split
  · exact b
  exact join_closed S a b

theorem upper {n : ℕ} (h : 1 ≤ n) {A B : Finset V} (a : A.card^4 ≤ n^3) :
    (update n A B).card^4 ≤ n^3 := by
  unfold update
  split
  · exact a
  rename_i small
  split
  · exact a
  rename_i fits
  split
  · exact le_of_not_gt fits
  rename_i tiny
  refine (Nat.pow_le_pow_left (sum_size A B) 4).trans ?_
  rw [mul_pow]
  apply (Nat.mul_le_mul (le_of_not_ge small) (le_of_not_ge tiny)).trans
  have t : n*n ≤ n*n*n := Nat.le_mul_of_pos_right _ h
  simpa only [pow_succ,pow_zero,one_mul] using t

theorem fails {n : ℕ} {A B : Finset V} (a : Closed S A) (b : Closed S B)
    (h : (update n A B).card^4 < n) :
    A.card^4 < n ∧ A ⊆ update n A B ∧ (B.card^4 ≤ n^3 → B ⊆ update n A B) := by
  unfold update at *
  split at h
  · omega
  rename_i small
  rw [if_neg small]
  refine ⟨lt_of_not_ge small,?_⟩
  split
  · exact ⟨Finset.Subset.refl _,fun t => by omega⟩
  rename_i fit
  rw [if_neg fit] at h
  split at h
  · omega
  rename_i tiny
  rw [if_neg tiny]
  exact ⟨fun x hx => sum_mem.mpr ⟨_,hx,_,b.zero,add_zero _⟩,
    fun _ y hy => sum_mem.mpr ⟨_,a.zero,_,hy,zero_add _⟩⟩

variable [Fintype V]

def scan : List V → Finset V
  | [] => {0}
  | x::L => update (Fintype.card V) (scan L) (cyclic S x)

def accept (T : Finset V) := Fintype.card V ≤ T.card^4 ∧ T.card^4 ≤ (Fintype.card V)^3

def split (L : List V) : Option (Finset V) :=
  let A := scan S L
  if Fintype.card V ≤ A.card^4 then some A else none

theorem invariant (L : List V) :
    Closed S (scan S L) ∧ (scan S L).card^4 ≤ (Fintype.card V)^3 := by
  have pos : 1 ≤ Fintype.card V := Fintype.card_pos
  induction L with
  | nil =>
    simp only [scan,Finset.card_singleton,one_pow]
    refine ⟨⟨by simp,?_,?_⟩,Nat.one_le_pow _ _ pos⟩ <;> simp
  | cons x L ih => exact ⟨preserves S ih.1 (closed S x),upper pos ih.2⟩

theorem covered {L : List V} (bad : (scan S L).card^4 < Fintype.card V)
    {x : V} (hx : x ∈ L) (small : (cyclic S x).card^4 ≤ (Fintype.card V)^3) :
    x ∈ scan S L := by
  induction L with
  | nil => exact (List.not_mem_nil hx).elim
  | cons y L ih =>
    have t := fails S (invariant S L).1 (closed S y) bad
    rcases List.mem_cons.mp hx with rfl | hx
    · exact t.2.2 small (self S _)
    exact t.2.1 (ih t.1 hx)

theorem sound {L : List V} {T : Finset V} (h : split S L = some T) :
    Closed S T ∧ accept T := by
  unfold split at h
  dsimp only at h
  split at h
  · rename_i good
    obtain rfl := Option.some.inj h
    exact ⟨(invariant S L).1,good,(invariant S L).2⟩
  contradiction

theorem complete {L : List V} (all : ∀ x, x ∈ L) :
    split S L = none ↔ ¬∃ T : Finset V, Closed S T ∧ accept T := by
  constructor
  · intro h
    unfold split at h
    dsimp only at h
    split at h
    · contradiction
    rename_i fail
    rintro ⟨T,cl,low,high⟩
    have sub : T ⊆ scan S L := fun x hx =>
      covered S (lt_of_not_ge fail) (all x)
        ((Nat.pow_le_pow_left (Finset.card_le_card (smallest S cl hx)) 4).trans high)
    exact fail (low.trans (Nat.pow_le_pow_left (Finset.card_le_card sub) 4))
  intro empty
  cases h : split S L with
  | none => rfl
  | some T => exact (empty ⟨T,sound S h⟩).elim

end QIso.CyclicScan
