import Quasigroup.ClusterReach
import Quasigroup.ClusterTheorem

/-! Executable partition of a finite list of homomorphisms by the sizes of their pairwise differences. -/
set_option autoImplicit false
namespace QIso.Cluster
open Finset
universe u v w t s i j
attribute [local instance] QIso.Interpolate.homEq
variable {X : Type u} [AddCommGroup X] [Fintype X] {Y : Type v} [AddCommGroup Y] [DecidableEq Y]
  {A F : Finset (X →+ Y)} {R : ℕ}

def edgeTest (R : ℕ) (f g : A) :=
  decide ((univ.image (⇑(f.val-g.val))).card ≤ R^2)

theorem weight (L : X →+ Y) : (univ.image L).card = volume L := by
  rw [← Cluster.count]
  exact congrArg Finset.card (by ext x; simp)

theorem connected_iff (R : ℕ) (f g : A) :
    g ∈ reach (edgeTest R) f ↔ linked R f g := by
  rw [reach_iff]
  simp only [edgeTest,decide_eq_true_eq,weight,linked]

def component (R : ℕ) (f : A) := (reach (edgeTest R) f).image Subtype.val

def blocks (A : Finset (X →+ Y)) (R : ℕ) := A.attach.image (component R)

theorem component_eq (R : ℕ) (f : A) : component R f = piece R f := by
  ext L
  rw [component,mem_image,slot_iff]
  simp only [connected_iff]

theorem blocks_eq (A : Finset (X →+ Y)) (R : ℕ) : blocks A R = parts A R := by
  ext S
  simp only [blocks,parts,mem_image,component_eq]

theorem spec (A : Finset (X →+ Y)) (R : ℕ) (F : Finset (X →+ Y)) :
    F ∈ blocks A R ↔ ∃ f : A, piece R f = F := by
  rw [blocks,mem_image]
  simp only [mem_attach,true_and,component_eq]

end QIso.Cluster

