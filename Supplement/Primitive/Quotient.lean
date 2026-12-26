import Supplement.Primitive.Regular
import Quasigroup.SocleAut

/-!
# A simple quotient and its conjugates

For a nonabelian minimal normal subgroup any simple quotient is
nonabelian. The kernels of the conjugate maps intersect trivially.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal]

theorem simple_factor [Finite G] (a : Socle.Atom M) (b : Nonabelian M) :
    ∃ (T : Type u) (_ : Group T) (_ : IsSimpleGroup T) (q : M →* T),
      Function.Surjective q ∧ Nonabelian T := by
  haveI := (Subgroup.nontrivial_iff_ne_bot M).mpr a.nonzero
  obtain ⟨T,g,s,q,h⟩ := simple_quotient M
  refine ⟨T,g,s,q,h,?_⟩
  by_contra c
  have d : ⁅M,M⁆ ≠ (⊥ : Subgroup G) := by
    intro e
    obtain ⟨x,y,k⟩ := b
    have t := commutator_mem_commutator x.property y.property
    rw [e,mem_bot] at t
    exact k (Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp t))
  have l := a.minimal _ (commutator_normal _ _) ((commutator_le_inf M M).trans inf_le_left) d
  have m : M ≤ q.ker.map M.subtype := by
    apply l.trans
    apply commutator_le.mpr
    intro x hx y hy
    let s : M := ⟨x,hx⟩
    let t : M := ⟨y,hy⟩
    refine ⟨⁅s,t⁆,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact by_contra fun n => c ⟨_,_,n⟩
  exact proper_kernel h (top_unique (map_subtype_le_map_subtype.mp ((map_subtype_le _).trans m)))

def row (q : M →* T) (g : G) : M →* T := q.comp (conjugate M g).toMonoidHom

theorem row_mul (q : M →* T) (g h : G) (x : M) :
    row q (g*h) x = row q g (conjugate M h x) := by
  change q ((conjugate M) (g*h) x) = _
  rw [map_mul]
  rfl

theorem row_inner (q : M →* T) (g : G) (a x : M) :
    row q (a.val*g) x = q a * row q g x * (q a)⁻¹ := by
  rw [row_mul]
  change q (a * (conjugate M g x) * a⁻¹) = _
  rw [map_mul,map_mul,map_inv]
  rfl

theorem row_factor (q : M →* T) (g : G) (a : M) :
    (row q (a.val*g)).ker = (row q g).ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,row_inner,mul_inv_eq_iff_eq_mul,one_mul,
    mul_eq_left]

theorem separates [Nontrivial T] (a : Socle.Atom M)
    {q : M →* T} (sur : Function.Surjective q) (x : M) (h : ∀ g : G, row q g x = 1) :
    x = 1 := by
  let U := ⨅ g : G, (row q g).ker
  have normal : (U.map M.subtype).Normal := by
    constructor
    rintro _ ⟨y,k,rfl⟩ g
    refine ⟨conjugate M g y,Subgroup.mem_iInf.mpr fun b => ?_,rfl⟩
    apply MonoidHom.mem_ker.mpr
    rw [←row_mul]
    exact MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp k _)
  have small : U.map M.subtype = ⊥ := by
    by_contra nz
    have u : U = ⊤ := top_unique (map_subtype_le_map_subtype.mp
      ((map_subtype_le _).trans (a.minimal _ normal (map_subtype_le U) nz)))
    apply proper_kernel sur
    refine top_unique (fun y _ => MonoidHom.mem_ker.mpr ?_)
    have t := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp (show y ∈ U by rw [u]; trivial) 1)
    change q (conjugate M 1 y) = 1 at t
    rwa [map_one,MulAut.one_apply] at t
  have v : x ∈ U := Subgroup.mem_iInf.mpr fun g => MonoidHom.mem_ker.mpr (h g)
  rwa [(map_eq_bot_iff_of_injective _ M.subtype_injective).mp small,mem_bot] at v

end QIso.Supplement.Primitive
