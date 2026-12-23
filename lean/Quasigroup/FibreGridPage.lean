import Quasigroup.FibreGridBill

/-! Each page stores a single round of all source and mark pairs, with states on the actual image. Reading an entry is a list lookup. The evaluation ledger counts all entries. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGrid
open Short Schreier Glue Equiv Consistency Records Sweep FibreLink FibreMeter
universe u
variable {G I X : Type u} [Group G] {b : ℝ}
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 370000

open FibreNode FibreMeet Glue.Active
variable {H J : Type u} [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} {B : Extension.Tests π J}
    [Fintype I] [∀ i, IsSimpleGroup (T i)] {na : ∀ i, Diagonal.Nonabelian (T i)}
    [Finite X] {M : Route D na X} {s : ℕ}

abbrev Data (G I X : Type u) [Group G] := List (Matrix.Cell G (I × I) (X × X))
def read (L : Data G I X) (i j : I) (x y : X) : State G := Matrix.read L (i,j) (x,y)

def Valid (B : Extension.Tests π J) (M : Route D na X) (s : ℕ) (L : Data π.range I X) :=
  ∀ i j x y, (reply (read L i j x y)).Correct (fun g => M.Cell B s i j x y g.val)

structure Page (B : Extension.Tests π J) (M : Route D na X) (s : ℕ) (p : ℝ) where
  raw : Data π.range I X
  ok : Valid B M s raw
  cost : ℕ
  paid : (cost:ℝ) ≤ p

def count (I X : Type u) := Nat.card I^2 * Nat.card X^2
abbrev Build (G I X : Type u) [Group G] (b : ℝ) := I → I → X → X → Result G b
variable (f : Build π.range I X b)
def Good (B : Extension.Tests π J) (M : Route D na X) (s : ℕ)
    (f : Build π.range I X b) :=
  ∀ i j x y, (reply (f i j x y).state).Correct (fun g => M.Cell B s i j x y g.val)

@[noinline] def records :=
  (Matrix.pairs (I × I) (X × X)).map fun z => (z,f z.1.1 z.1.2 z.2.1 z.2.2)

def materialize (h : Good B M s f) : Page B M s (count I X*b) where
  raw := (records f).map (fun z => (z.1,z.2.state))
  ok := by
    let T : Matrix.Query π.range (I × I) (X × X) := fun _ _ i x =>
      (f i.1 i.2 x.1 x.2).state
    have e : (records f).map (fun z => (z.1,z.2.state)) = Matrix.store T [] := by
      simp only [records,List.map_map,Function.comp_def,Matrix.store,T]
    intro i j x y
    rw [e,read,Matrix.stored]
    exact h i j x y
  cost := ((records f).map fun z => z.2.spent).sum
  paid := by
    have e : (records f).length = count I X := by
      rw [records,List.length_map,Matrix.pairs]
      change (BatchSlice.list (I × I) ×ˢ BatchSlice.list (X × X)).length = _
      rw [List.length_product,
        BatchSlice.size,BatchSlice.size,Nat.card_prod,Nat.card_prod,count,sq,sq]
    rw [←e]
    exact sum _ _ (fun z => z.2.paid)

end QIso.FibreGrid

