import Quasigroup.PositionTour

/-! Test stabilizer containment on a list of generators. The two
colorings share the same search, including its choices of representatives. -/
set_option autoImplicit false
namespace QIso.Position
open Schreier Short Glue
universe u v w r
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {Y : Type w} [MulAction G Y] [DecidableEq Y] [Fintype Y]
  (S : List G)

def Supports (x : X) (y : Y) := ∀ a ∈ groupOf S, a • y = y → a • x = x

omit [DecidableEq Y] [Fintype Y] in
theorem acts {x : X} {y : Y} (good : Supports S x y)
    {a d : G} (ha : a ∈ groupOf S) (hd : d ∈ groupOf S) (e : a • y = d • y) :
    a • x = d • x := by
  apply inv_smul_eq_iff.mp
  rw [← mul_smul]
  exact good _ ((groupOf S).mul_mem ((groupOf S).inv_mem hd) ha)
    (by rw [mul_smul,e,inv_smul_smul])

variable [DecidableEq X]

def test (x : X) (y : Y) : Bool := (generators S y).all (fixes x)

def first (ys : List Y) (x : X) := ys.find? (test S x)

theorem test_ok (x : X) (y : Y) : test S x y = true ↔ Supports S x y := by
  have h : groupOf S ⊓ stabilizes y ≤ stabilizes (G := G) x ↔ Supports S x y :=
    ⟨fun m a ha e => m (show a ∈ groupOf S ⊓ stabilizes y from ⟨ha,e⟩),
      fun m a ha => m a ha.1 ha.2⟩
  rw [← h, ← stab, test, List.all_eq_true, groupOf, Subgroup.closure_le]
  exact ⟨fun h a ha => (fixes_ok x a).mp (h a ha),
    fun h a ha => (fixes_ok x a).mpr (h ha)⟩

variable {ys : List Y} {x : X} {y : Y}

theorem choice_ok (h : first S ys x = some y) : Supports S x y :=
  (test_ok S x y).mp (List.find?_some h)

theorem success : (∃ z, first S ys x = some z) ↔ ∃ z ∈ ys, Supports S x z := by
  simp only [← Option.isSome_iff_exists,first,List.find?_isSome,test_ok]

end QIso.Position
