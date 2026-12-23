import Quasigroup.CyclicRead

/-! Every equivariant map on a cyclic source survives the size check at its unique seed. The proof uses its graph only for containment. -/
set_option autoImplicit false
namespace QIso.CyclicScan
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

variable [DecidableEq X] [Fintype X] [DecidableEq Y] [Fintype Y]
  (S : List G) (x : X) (y : Y)

variable (all : groupOf S = ⊤) (gen : Spans G x) (ok : single S x y = true)

def graph (f : X →+ Y) := (Finset.univ : Finset X).image (fun a => (a,f a))

omit [Fintype Y] in
theorem mem_graph (f : X →+ Y) (z : X × Y) : z ∈ graph f ↔ f z.1 = z.2 := by
  rcases z with ⟨a,b⟩
  simp [graph]

variable (f : X →+ Y) (law : ∀ (g : G) a, f (g • a) = g • f a)

include law in
theorem inside : pairs S x (f x) ⊆ graph f := by
  apply smallest
  · constructor
    · exact (mem_graph f _).mpr (map_zero f)
    · intro z a w b
      apply (mem_graph f _).mpr
      change f (z.1-w.1) = z.2-w.2
      rw [map_sub,(mem_graph _ _).mp a,(mem_graph _ _).mp b]
    intro g _ z h
    apply (mem_graph f _).mpr
    change f (g • z.1) = g • z.2
    rw [law,(mem_graph _ _).mp h]
  exact (mem_graph _ _).mpr rfl

include law in
theorem accepted : single S x (f x) = true :=
  decide_eq_true ((Finset.card_le_card (inside S x f law)).trans
    (Finset.card_image_le.trans (Finset.card_le_univ _)))

include law all gen in
theorem recovers : hom S x (f x) all gen (accepted S x f law) = f := by
  apply AddMonoidHom.ext
  intro a
  exact ((mem_graph f _).mp (inside S x f law (entry S x _ all gen (accepted S x f law) a))).symm

end QIso.CyclicScan
