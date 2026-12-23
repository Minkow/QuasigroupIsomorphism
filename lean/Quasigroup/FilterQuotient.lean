import Quasigroup.BlockFilter
import Quasigroup.FlagFactors

/-! Every block polynomial preserves every invariant subquotient
relation. In particular an identity on the ambient module can
be transferred without an equivariant splitting. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing.Patch
universe u v w i
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
  {W : Type w} [AddCommGroup W] [DistribMulAction G W]
  {s t : G} {a b : Shape} {x : V}

open Tensor

variable (R : Section G V W) {y : W}

theorem along (a : Shape) (s : G) (h : R.rel x y) :
    R.rel (project a s V x) (project a s W y) := by
  letI := Section.subAction R.domain_stable
  let u : R.domain := ⟨x,y,h⟩
  have e : R.proj u = y := R.projects.mpr h
  have i := pass a (x := u) (s := s) R.domain.subtype (fun _ => rfl)
  have j := pass a (x := u) (s := s) R.proj (by
    intro n
    apply R.projects.mpr
    exact R.equiv _ (R.graph u))
  rw [e] at j
  rw [show project a s V x = R.domain.subtype (project a s R.domain u) from i.symm]
  exact R.projects.mp j

theorem along_pair (a b : Shape) (s t : G) (h : R.rel x y) :
    R.rel (project a s V (project b t V x)) (project a s W (project b t W y)) :=
  along R _ _ (along R _ _ h)

include R

theorem transfer_zero (drop : ∀ v : V, project a s V (project b t V v) = 0) (y : W) :
    project a s W (project b t W y) = 0 := by
  obtain ⟨x,h⟩ := R.onto y
  have e := along_pair R a b s t h
  rw [drop] at e
  exact R.unique e R.zero

theorem transfer_fixed (g : G)
    (fix : ∀ v : V, g • project a s V (project b t V v) = project a s V (project b t V v))
    (y : W) : g • project a s W (project b t W y) = project a s W (project b t W y) := by
  obtain ⟨x,h⟩ := R.onto y
  have e := along_pair R a b s t h
  have k := R.equiv g e
  rw [fix] at k
  exact R.unique k e

end QIso.BlockTest
