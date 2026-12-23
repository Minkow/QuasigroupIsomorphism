import Quasigroup.ForecastAdvance
import Quasigroup.ForecastRankCost

/-! Partition an initial square of distinct observed colors into disjoint rows. The order is local to the source. A target need only read the chosen row of labels. -/
set_option autoImplicit false
namespace QIso.Palette
open Finset
universe u v w s t i j
variable {X : Type u} {Y : Type v} {Z : Type w} {K r W l d : ℕ}
  [Fintype X] [DecidableEq Y] (f : X → Y) (xs : List X)

def observed := univ.image f
def labels := (xs.map f).dedup

def pull (D : Finset Y) := univ.filter fun x => f x ∈ D

def Bad (K : ℕ) (S : Finset X) :=
  K < S.card ∧ S.card*K < Fintype.card X

instance badDecidable {S : Finset X} : Decidable (Bad K S) :=
  inferInstanceAs (Decidable (K < S.card ∧ S.card*K < Fintype.card X))

omit [Fintype X] in
theorem listed : (labels f xs).Nodup := List.nodup_dedup _

theorem seen (all : ∀ x, x ∈ xs) : (labels f xs).toFinset = observed f := by
  ext y
  simp only [labels,List.mem_toFinset,List.mem_dedup,List.mem_map,observed,mem_image,
    mem_univ,true_and]
  exact ⟨fun ⟨x,_,v⟩ => ⟨x,v⟩,fun ⟨x,v⟩ => ⟨x,all _,v⟩⟩

theorem amount (all : ∀ x, x ∈ xs) : (labels f xs).length = (observed f).card := by
  rw [← seen f xs all,List.toFinset_card_of_nodup (listed f xs)]

variable (L : List Y) (h : r*r ≤ L.length)
def pick (r : ℕ) (h : r*r ≤ L.length) (a : Fin r × Fin r) :=
  L.get (Fin.castLE h (finProdFinEquiv a))

def row (r : ℕ) (h : r*r ≤ L.length) (a : Fin r) :=
  univ.image fun j => pick L r h (a,j)

omit [DecidableEq Y] in
theorem pick_inj (v : L.Nodup) : Function.Injective (pick L r h) := by
  intro a b e
  have a' := congrArg Fin.val (v.get_inj_iff.mp e)
  exact finProdFinEquiv.injective (Fin.ext a')

theorem width (v : L.Nodup) (a : Fin r) : (row L r h a).card = r := by
  unfold row
  have i : Function.Injective (fun j => pick L r h (a,j)) :=
    fun x y e => congrArg Prod.snd (pick_inj L h v e)
  rw [card_image_of_injective _ i,card_univ,Fintype.card_fin]

theorem realized (all : ∀ x, x ∈ xs) (e : r*r ≤ (labels f xs).length) (a : Fin r) :
    row (labels f xs) r e a ⊆ observed f := by
  rw [← seen f xs all]
  intro y m
  obtain ⟨u,_,rfl⟩ := mem_image.mp m
  exact List.mem_toFinset.mpr (List.get_mem _ _)

theorem separate (v : L.Nodup) :
    ((univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun a => pull f (row L r h a)) := by
  intro a _ b _ z
  apply disjoint_left.mpr
  intro x m n
  obtain ⟨i,_,u⟩ := mem_image.mp (mem_filter.mp m).2
  obtain ⟨j,_,w⟩ := mem_image.mp (mem_filter.mp n).2
  exact z (congrArg Prod.fst (pick_inj L h v (u.trans w.symm)))

end QIso.Palette

