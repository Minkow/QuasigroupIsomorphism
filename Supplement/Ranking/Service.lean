import Supplement.Ranking.Price
import Supplement.Grids.Contract

/-!
# Charging the stored vector once on a valid pair

The concrete drivers receive their colors through the two label maps.
The charge consists of one vector construction followed by the ordinary
engine charge. The construction is suspended until both grids pass.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Ranking
open AllOrders Colors Grids Trace Input Verification
variable {A : Type} [Fintype A] {n k t : ℕ} {X : Type}

abbrev Driver (A : Type) [Fintype A] (k n : ℕ) (X : Type) :=
  Labels A k → Labels A k → Grids.Family n X

def start (a : Unit → Codes (size A k)) (f : Driver A k n (Output A)) :=
  Grids.run (n := n) fun P Q =>
    let v := a ()
    let r := f (source v) (target v) P Q
    (r.state,work v+r.count)

def read (a : Unit → Codes (size A k)) (m : Driver A k n Meter) (D E : Grid) (s : Bits) :=
  Grids.run (n := n) (fun P Q =>
    let v := a ()
    let r := finish (m (source v) (target v) P Q) s
    (r.1,work v+r.2)) D E

def paid (c : ℕ) (x : Option X × ℕ) : Option X × ℕ :=
  (x.1,x.2+if x.1.isSome then c else 0)

theorem paid_run (f : Engine n X) (c : ℕ) (D E : Grid) :
    Grids.run (n := n) (fun P Q => ((f P Q).1,c+(f P Q).2)) D E =
      paid c (Grids.run f D E) := by
  by_cases h : Valid n D ∧ Valid n E
  · rw [valid _ h,valid _ h]
    simp only [paid,Option.isSome_some,if_true]
    rw [Nat.add_comm c,Nat.add_assoc]
  rw [invalid _ h,invalid _ h]
  rfl

variable (D : Cut k) (a : Unit → Codes (size A k))
  (f : Driver A k n (Output A)) (m : Driver A k n Meter)
  (o : Grids.Family n (Output A)) (r : Grids.Family n Meter)
  (P : Table (Fin n) → Table (Fin n) → Prop)

structure Service (D : Cut k) (t : ℕ) (a : Unit → Codes (size A k))
    (f : Driver A k n (Output A)) (m : Driver A k n Meter)
    (o : Grids.Family n (Output A)) (r : Grids.Family n Meter)
    (P : Table (Fin n) → Table (Fin n) → Prop) : Prop where
  specification : Contract o r P (D.bound n)
  same_search : ∀ U V, start a f U V = paid (work (a ())) (Grids.search o U V)
  same_reader : ∀ U V s, read a m U V s = paid (work (a ())) (Grids.inspect r U V s)
  search_bound : ∀ U V, ((start a f U V).2 : ℝ) ≤ allowance D n t
  reader_bound : ∀ U V, ∃ B : ℕ, (B : ℝ) ≤ allowance D n t ∧ ∀ s,
    (read a m U V s).2 ≤ B ∧ ((read a m U V s).1 = some true → (read a m U V s).2 = B)

theorem serve (h : Contract o r P (D.bound n))
    (sf : f (source (a ())) (target (a ())) = o) (sm : m (source (a ())) (target (a ())) = r)
    (w : (work (a ()) : ℝ) ≤ overhead k t * D.bound n) : Service D t a f m o r P := by
  have x (U V : Grid) : start a f U V = paid (work (a ())) (Grids.search o U V) := by
    simp only [start,Grids.search,sf]
    exact paid_run (fun X Y => ((o X Y).state,(o X Y).count)) _ _ _
  have y (U V : Grid) (s : Bits) : read a m U V s = paid (work (a ())) (Grids.inspect r U V s) := by
    simp only [read,Grids.inspect,sm]
    exact paid_run (fun X Y => finish (r X Y) s) _ _ _
  have b : 0 ≤ D.bound n := by unfold Cut.bound; positivity
  refine ⟨h,x,y,?_,?_⟩
  · intro U V
    have p := h.search_bound U V
    simp only [x,paid,allowance,add_mul,Nat.cast_add]
    have e : ((if (Grids.search o U V).1.isSome then work (a ()) else 0 : ℕ) : ℝ) ≤
        work (a ()) := Nat.cast_le.mpr (by split <;> omega)
    linarith
  intro U V
  obtain ⟨B,u,z⟩ := h.reader_bound U V
  refine ⟨B+work (a ()),?_,fun s => ?_⟩
  · rw [Nat.cast_add,allowance,add_mul]
    linarith
  rw [y,paid]
  refine ⟨Nat.add_le_add (z s).1 (by split <;> omega),?_⟩
  intro e
  change (Grids.inspect r U V s).1 = some true at e
  simp only [e,Option.isSome_some,if_true,(z s).2 e]

end QIso.Supplement.Ranking
