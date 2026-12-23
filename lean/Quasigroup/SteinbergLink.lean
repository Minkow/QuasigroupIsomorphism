import Quasigroup.SteinbergCover

/-! A lifted elementary matrix is a commutator, initially with a choice of a third coordinate. Centrality removes the choice of representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)

def Cover.link (ik : i ≠ k) (kj : k ≠ j) (a b : K) := ⁅E.lift ik a,E.lift kj b⁆

theorem Cover.link_eq (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j) (a b : K) :
    E.π (E.link ik kj a b) = move K ij (a*b) := by
  rw [link,map_commutatorElement,E.lift_eq,E.lift_eq,across ij]

theorem Cover.identify (ik : i ≠ k) (kj : k ≠ j)
    (hx : E.π x = move K ik a) (hy : E.π y = move K kj b) :
    ⁅x,y⁆ = E.link ik kj a b := by
  rw [link,same_left E.central (hx.trans (E.lift_eq ik a).symm),
    same_right E.central (hy.trans (E.lift_eq kj b).symm)]

def spare (E : Cover N K G) (i j : N) : {k // i ≠ k ∧ k ≠ j} :=
  let h := Coefficient.pick4 E.room i j i j
  ⟨h.choose,h.choose_spec.1.symm,h.choose_spec.2.1⟩

def Cover.root (_ij : i ≠ j) (a : K) :=
  E.link (spare E i j).property.1 (spare E i j).property.2 a 1

theorem Cover.image (ij : i ≠ j) (a : K) : E.π (E.root ij a) = move K ij a := by
  rw [root,E.link_eq ij,mul_one]

end QIso.Steinberg

