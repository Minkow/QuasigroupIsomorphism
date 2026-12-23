import Quasigroup.Basic

/-!
# A quasigroup on the cells of a Latin square

This is the Krapež–Petrić construction in J. D. H. Smith,
*Semisymmetrization and Mendelsohn quasigroups* (2020), (3.2)–(3.3).
Its cyclic identity gives both divisions. Product maps between the
cell tables are exactly the row and column parts of isotopies.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Table
open Function Equiv
universe u v
variable {α : Type u} {β : Type v} (P : Table α) (Q : Table β)

def cellMul (x y : α × α) : α × α :=
  let t := P.mul x.1 y.2
  ((P.Rgt x.2).symm t,(P.L y.1).symm t)

theorem cell_iff (x y z : α × α) : P.cellMul x y = z ↔
    P.mul x.1 y.2 = P.mul z.1 x.2 ∧ P.mul x.1 y.2 = P.mul y.1 z.2 := by
  constructor
  · rintro rfl
    simp [cellMul]
  · rintro ⟨a,b⟩
    apply Prod.ext
    · exact (P.right x.2).injective (by simp [cellMul,a])
    · exact (P.left y.1).injective (by simp [cellMul,b])

theorem cell_turn {x y z : α × α} (e : P.cellMul x y = z) : P.cellMul y z = x := by
  obtain ⟨a,b⟩ := (P.cell_iff _ _ _).mp e
  exact (P.cell_iff _ _ _).mpr ⟨b.symm,b.symm.trans a⟩

def cells : Table (α × α) where
  mul := P.cellMul
  left x := bijective_iff_has_inverse.mpr ⟨fun z => P.cellMul z x,
    fun _ => P.cell_turn (P.cell_turn rfl),fun _ => P.cell_turn rfl⟩
  right y := bijective_iff_has_inverse.mpr ⟨P.cellMul y,
    fun _ => P.cell_turn rfl,fun _ => P.cell_turn (P.cell_turn rfl)⟩

theorem cells_iso {r c s : α ≃ β} (h : P.Isotopy Q r c s) :
    P.cells.Iso Q.cells (r.prodCongr c) := by
  intro x y
  apply Eq.symm
  apply (Q.cell_iff _ _ _).mpr
  obtain ⟨a,b⟩ := (P.cell_iff x y (P.cellMul x y)).mp rfl
  change Q.mul (r x.1) (c y.2) = Q.mul (r (P.cellMul x y).1) (c x.2) ∧
    Q.mul (r x.1) (c y.2) = Q.mul (r y.1) (c (P.cellMul x y).2)
  simp only [← h _ _,← a,← b,and_self]

def symbolLift (r c : α ≃ β) (b : α) : α ≃ β :=
  ((P.Rgt b).symm.trans r).trans (Q.Rgt (c b))

theorem isotopy_of_cells {r c : α ≃ β} (b : α)
    (h : P.cells.Iso Q.cells (r.prodCongr c)) :
    P.Isotopy Q r c (P.symbolLift Q r c b) := by
  intro a d
  have eq := (Q.cell_iff _ _ _).mp (h (a,b) (a,d)).symm
  exact eq.1.symm

theorem symbol_unique {r c s t : α ≃ β} (b : α)
    (h : P.Isotopy Q r c s) (h' : P.Isotopy Q r c t) : s = t := by
  apply Equiv.ext
  intro z
  obtain ⟨a,rfl⟩ := (P.right b).surjective z
  exact (h _ _).trans (h' _ _).symm

theorem cells_exact [Nonempty α] (r c : α ≃ β) :
    P.cells.Iso Q.cells (r.prodCongr c) ↔ ∃! s, P.Isotopy Q r c s := by
  obtain ⟨b⟩ := ‹Nonempty α›
  constructor
  · intro e
    have h := P.isotopy_of_cells Q b e
    exact ⟨_,h,fun _ ht => P.symbol_unique Q b ht h⟩
  · rintro ⟨s,h,_⟩
    exact P.cells_iso Q h

end QIso.Table
