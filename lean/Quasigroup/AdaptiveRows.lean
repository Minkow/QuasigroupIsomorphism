import Quasigroup.PositionTable

/-! There is one row for each input point. Rows can have different
tuple types. Moving the arguments of the rows preserves all solutions. -/
set_option autoImplicit false
namespace QIso.Position
open Short Glue
universe u v w r
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] {Y : X → Type w}
    [∀ x, MulAction G (Y x)] [∀ x, DecidableEq (Y x)] [∀ x, Fintype (Y x)]
    (S : List G) (w : ∀ x, Y x) {C : Type r}

def rows (c : X → C) (x : X) (v : Y x) := row S x (w x) c v

theorem rows_iff (support : ∀ x, Supports S x (w x))
    (c d : X → C) {g : G} (hg : g ∈ groupOf S) :
    (∀ x v, rows S w c x v = rows S w d x (g • v)) ↔ ∀ x, c x = d (g • x) := by
  constructor
  · intro h x
    have a := h x (w x)
    have base := row_hit S (support x) c (groupOf S).one_mem
    rw [one_smul,one_smul] at base
    rw [rows,rows,base,row_hit S (support x) d hg] at a
    exact Option.some.inj a
  exact fun h x => row_moves S (support x) hg h

theorem rows_reply (support : ∀ x, Supports S x (w x))
    (c d : X → C) (Q : G → Prop) (inside : ∀ g, Q g → g ∈ groupOf S) (a : Reply G) :
    a.Correct (fun g => Q g ∧ ∀ x v, rows S w c x v = rows S w d x (g • v)) ↔
    a.Correct (fun g => Q g ∧ ∀ x, c x = d (g • x)) := by
  refine forall_congr' fun g => iff_congr ?_ Iff.rfl
  exact and_congr_right fun hg => rows_iff S w support c d (inside g hg)

end QIso.Position
