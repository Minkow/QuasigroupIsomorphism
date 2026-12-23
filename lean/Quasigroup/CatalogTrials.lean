import Quasigroup.CatalogPick

/-! A list indexed by a finite type counts trials with multiplicity. Even a list of functions is combined without testing equality of those functions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe s t u v w i j a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
variable {Y : Type b} {X : Type a} {V : I → Type c}

structure Trials (X : Type a) where
  index : Type s
  finite : Fintype index
  value : index → X

attribute [instance] Trials.finite

namespace Trials
variable (P : Trials.{s} X) (Q : Trials.{s} Y)

def count := Fintype.card P.index

def items : List X := (univ : Finset P.index).toList.map P.value

theorem items_length : P.items.length = P.count := by
  simp [items,count]

theorem present (i : P.index) : P.value i ∈ P.items :=
  List.mem_map.mpr ⟨i,mem_toList.mpr (mem_univ _),rfl⟩

def change (f : X → Y) : Trials.{s} Y := ⟨P.index,P.finite,f ∘ P.value⟩

theorem change_count (f : X → Y) : (P.change f).count = P.count := rfl

def zip : Trials.{s} (X × Y) where
  index := P.index × Q.index
  finite := inferInstanceAs (Fintype (P.index × Q.index))
  value v := (P.value v.1,Q.value v.2)

theorem zip_count : (P.zip Q).count = P.count * Q.count := Fintype.card_prod _ _

def trials (S : Finset X) : Trials.{a} X := ⟨S,inferInstanceAs (Fintype S),Subtype.val⟩

theorem trials_count (S : Finset X) : (trials S).count = S.card := Fintype.card_coe _

def skip (X : Type a) : Trials.{s} X :=
  ⟨PEmpty,inferInstanceAs (Fintype PEmpty),PEmpty.elim⟩

theorem skip_count : (skip.{s} X).count = 0 := by simp [count,skip]

variable [Fintype I] (R : ∀ i, Trials.{s} (V i))

def all : Trials.{max j s} (∀ i, V i) where
  index := ∀ i, (R i).index
  finite := inferInstanceAs (Fintype (∀ i, (R i).index))
  value f i := (R i).value (f i)

theorem all_count : (all R).count = ∏ i, (R i).count := Fintype.card_pi

theorem cost (b : ∀ i, (R i).count ≤ 2^n) :
    (all R).count ≤ 2^(n*Fintype.card I) := by
  rw [all_count,pow_mul]
  exact (prod_le_prod' fun i _ => b i).trans_eq (by simp)

end Trials

end QIso.Catalog

