import Quasigroup.CyclicPair

/-! A positive size test makes the closed relation the graph of an additive equivariant map. Recover values by finite lookup. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

variable [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y]
  (S : List G) (x : X) (y : Y)

variable (all : groupOf S = ⊤) (gen : Spans G x) (ok : single S x y = true)

include all gen ok

theorem unique (a : X) :
    ∃! b : Y, b ∈ Finset.univ ∧ (a,b) ∈ pairs S x y := by
  obtain ⟨b,h⟩ := total S x y all gen a
  exact ⟨b,⟨Finset.mem_univ _,h⟩,fun c k => congrArg Prod.snd (inj S x y all gen ok k.2 h rfl)⟩

def read (a : X) : Y :=
  Finset.choose _ _ (unique S x y all gen ok a)

theorem entry (a : X) : (a,read S x y all gen ok a) ∈ pairs S x y :=
  (Finset.choose_spec _ _ (unique S x y all gen ok a)).2

theorem lookup {a : X} {b : Y} (m : (a,b) ∈ pairs S x y) : read S x y all gen ok a = b :=
  congrArg Prod.snd (inj S x y all gen ok (entry S x y all gen ok a) m rfl)

def hom : X →+ Y where
  toFun := read S x y all gen ok
  map_zero' := lookup S x y all gen ok (closed S (x,y)).zero
  map_add' a b := lookup S x y all gen ok
    ((subgroup S x y).add_mem (entry S x y all gen ok a) (entry S x y all gen ok b))

theorem start : hom S x y all gen ok x = y :=
  lookup S x y all gen ok (self S (x,y))

theorem equivariant (g : G) (a : X) :
    hom S x y all gen ok (g • a) = g • hom S x y all gen ok a :=
  lookup S x y all gen ok ((closed S (x,y)).act g (by rw [all]; trivial)
    _ (entry S x y all gen ok a))

end QIso.CyclicScan
