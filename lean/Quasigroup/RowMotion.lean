import Quasigroup.RowBoundary

/-! An action preserving the legal row kernels induces a unique
action on their quotients. The direction of q is pullback. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Finset Module LinearMap Submodule
universe u v w x y
variable {k : Type u} [Field k] {I : Type v} {J : Type w}
    {E : I → Type x} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    {strip : J → Finset I}

namespace Rows
variable (L : Rows k E strip) (f : Space E →ₗ[k] Space E) (q : J → J)

def atRow (j : J) : Space E →ₗ[k] L.D j := (LinearMap.proj j).comp L.boundary

theorem right (j : J) :
    ∃ t : L.D j →ₗ[k] Space E, (L.atRow j).comp t = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective _ (range_eq_top.mpr (L.onto j))

def lift (j : J) := (L.right j).choose

theorem right_inv (j : J) (x : L.D j) : L.boundary (L.lift j x) j = x :=
  DFunLike.congr_fun (L.right j).choose_spec x

def compatible := ∀ (x : Space E) (j : J), read k E (strip (q j)) x ∈ L.legal (q j) →
    read k E (strip j) (f x) ∈ L.legal j

def move : Space L.D →ₗ[k] Space L.D :=
  LinearMap.pi fun j => (L.atRow j).comp (f.comp
    ((L.lift (q j)).comp (LinearMap.proj (q j))))

theorem moving : BlockMap (L.move f q) q := by
  intro x j e
  change L.atRow j (f (L.lift (q j) (x (q j)))) = 0
  rw [e,map_zero,map_zero,map_zero]

theorem intertwine (h : L.compatible f q) (x : Space E) :
    L.boundary (f x) = L.move f q (L.boundary x) := by
  funext j
  let y := L.lift (q j) (L.boundary x (q j))
  have r : L.boundary (x-y) (q j) = 0 := by
    rw [map_sub,Pi.sub_apply,show L.boundary y (q j) = _ from L.right_inv _ _,sub_self]
  have e : L.boundary (f (x-y)) j = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
    (h _ j ((Submodule.Quotient.mk_eq_zero _).mp r))
  rw [map_sub,map_sub,Pi.sub_apply] at e
  exact sub_eq_zero.mp e

theorem unique (u : Space L.D →ₗ[k] Space L.D) (rel : BlockMap u q)
    (inter : ∀ x, L.boundary (f x) = u (L.boundary x)) : u = L.move f q := by
  apply LinearMap.ext
  intro y
  funext j
  let x := L.lift (q j) (y (q j))
  have e := rel (y - L.boundary x) j (by
    rw [Pi.sub_apply,show L.boundary x (q j) = _ from L.right_inv _ _,sub_self])
  rw [map_sub,Pi.sub_apply,← inter] at e
  exact sub_eq_zero.mp e

theorem identity : L.move LinearMap.id _root_.id = LinearMap.id :=
  (L.unique _ _ _ (fun _ _ h => h) (fun _ => rfl)).symm

theorem comp (g : Space E →ₗ[k] Space E) (r : J → J)
    (hf : L.compatible f q) (hg : L.compatible g r) :
    L.move (f.comp g) (r ∘ q) = (L.move f q).comp (L.move g r) := by
  symm
  apply L.unique
  · intro x j h
    exact L.moving _ _ _ j (L.moving _ _ _ (q j) h)
  intro x
  rw [comp_apply,comp_apply,L.intertwine f q hf,L.intertwine g r hg]

end Rows
end QIso.Gluing
