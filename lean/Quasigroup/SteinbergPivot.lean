import Quasigroup.SteinbergThree
import Quasigroup.SteinbergLink

/-! Moving the intermediate coordinate through a fourth distinct coordinate gives the full Steinberg commutator relation with no undetermined central factor. -/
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

theorem Cover.change (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j)
    (il : i ≠ l) (lj : l ≠ j) (kl : k ≠ l) (a b : K) :
    E.link ik kj a b = E.link il lj (a*b) 1 := by
  let x := E.lift ik a
  let y := E.lift kl b
  let z := E.lift lj 1
  have ex := E.lift_eq ik a
  have ez := E.lift_eq lj 1
  have u : E.π ⁅x,y⁆ = move K il (a*b) := E.link_eq il ik kl a b
  have v : E.π ⁅y,z⁆ = move K kj b := by simpa using E.link_eq kj kl lj b 1
  have w : E.π ⁅⁅x,y⁆,z⁆ = move K ij (a*b) := by
    rw [map_commutatorElement,u,show E.π z = _ from ez,across ij,mul_one]
  have t := balance (E.quiet ik lj ij kl ex ez) (E.quiet il kj ij kl.symm u v)
    (E.quiet ij kj ij kj.symm w v)
  exact (E.identify ik kj ex v).symm.trans (t.symm.trans (E.identify il lj u ez))

theorem Cover.product (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j) (a b : K) :
    E.link ik kj a b = E.root ij (a*b) := by
  let d := spare E i j
  obtain ⟨l,li,lj,lk,ld⟩ := Coefficient.pick4 E.room i j k d.val
  have h := E.change ij d.property.1 d.property.2 li.symm lj ld.symm (a*b) 1
  rw [mul_one] at h
  exact (E.change ij ik kj li.symm lj lk.symm a b).trans h.symm

theorem Cover.chain (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j) (a b : K) :
    ⁅E.root ik a,E.root kj b⁆ = E.root ij (a*b) :=
  (E.identify ik kj (E.image ik a) (E.image kj b)).trans (E.product ij ik kj a b)

theorem Cover.separate (ij : i ≠ j) (kl : k ≠ l) (il : i ≠ l) (jk : j ≠ k)
    (a b : K) : Commute (E.root ij a) (E.root kl b) :=
  E.quiet ij kl il jk (E.image ij a) (E.image kl b)

end QIso.Steinberg

