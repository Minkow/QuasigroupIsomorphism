import Quasigroup.PositionChoice

/-! Gather one row for every input point. Off-orbit values are separated
from genuine colors even when the input color type already has a default. -/
set_option autoImplicit false
namespace QIso.Position
open Schreier Short Glue
universe u v w r
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {Y : Type w} [MulAction G Y] [DecidableEq Y] [Fintype Y]
  (S : List G)
variable {C : Type r}

def row (x : X) (y : Y) (c : X → C) (v : Y) : Option C :=
  (locate S y v).map (fun a => c (a • x))

theorem row_hit {x : X} {y : Y} (good : Supports S x y)
    (c : X → C) {a : G} (ha : a ∈ groupOf S) :
    row S x y c (a • y) = some (c (a • x)) := by
  obtain ⟨t,e⟩ := covers S (y := y) ha
  obtain ⟨m,f⟩ := found S e
  rw [row,e,Option.map_some,acts S good m ha f]

theorem row_moves {x : X} {y : Y} (good : Supports S x y)
    {c d : X → C} {g : G} (hg : g ∈ groupOf S)
    (moves : ∀ u, c u = d (g • u)) (v : Y) :
    row S x y c v = row S x y d (g • v) := by
  by_cases hv : ∃ a ∈ groupOf S, a • y = v
  · obtain ⟨a,ha,rfl⟩ := hv
    rw [row_hit S good c ha, ← mul_smul, row_hit S good d ((groupOf S).mul_mem hg ha),
      mul_smul, moves]
  have other : ¬∃ a ∈ groupOf S, a • y = g • v := by
    rintro ⟨a,ha,e⟩
    exact hv ⟨_, (groupOf S).mul_mem ((groupOf S).inv_mem hg) ha,
      by rw [mul_smul,e,inv_smul_smul]⟩
  rw [row,row,(missed S).mpr hv,(missed S).mpr other]
  rfl

variable [DecidableEq X] (ys : List Y)

def table (c : X → C) (v : Y) (x : X) : Option C :=
  (first S ys x).bind (fun y => row S x y c v)

theorem table_iff (cover : ∀ x : X, ∃ y ∈ ys, Supports S x y)
    (c d : X → C) {g : G} (hg : g ∈ groupOf S) :
    (∀ v, table S ys c v = table S ys d (g • v)) ↔ ∀ u, c u = d (g • u) := by
  constructor
  · intro h x
    obtain ⟨y,e⟩ := (success S).mpr (cover x)
    have t := choice_ok S e
    have at_one := row_hit S t c (groupOf S).one_mem
    rw [one_smul, one_smul] at at_one
    have a := congrFun (h y) x
    rw [table,table,e,Option.bind_some,Option.bind_some,at_one,row_hit S t d hg] at a
    exact Option.some.inj a
  intro h v
  funext x
  obtain ⟨y,e⟩ := (success S).mpr (cover x)
  rw [table,table,e,Option.bind_some,Option.bind_some]
  exact row_moves S (choice_ok S e) hg h v

theorem reply_iff (cover : ∀ x : X, ∃ y ∈ ys, Supports S x y)
    (c d : X → C) (Q : G → Prop) (within : ∀ g, Q g → g ∈ groupOf S) (w : Reply G) :
    w.Correct (fun g => Q g ∧ ∀ v, table S ys c v = table S ys d (g • v)) ↔
    w.Correct (fun g => Q g ∧ ∀ u, c u = d (g • u)) := by
  refine forall_congr' fun g => iff_congr ?_ Iff.rfl
  exact and_congr_right fun hg => table_iff S ys cover c d (within g hg)

end QIso.Position
