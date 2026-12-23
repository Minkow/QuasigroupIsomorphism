import Quasigroup.SingleAssembly

/-! The kernel over the old base is isomorphic to the full direct
product of its restrictions to single batches. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Equiv Active Finset
universe u v w t
variable {α G : Type u} [Group G] {P : Table α} {V : Family P}
    {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}

namespace Base
variable (U : Base V G)

variable (c : Paint α arity τ)

def profiles : (U.base c).ker →* (∀ i, U.slot c i) where
  toFun g i := (U.evaluate c i).rangeRestrict g
  map_one' := funext fun i => map_one (U.evaluate c i).rangeRestrict
  map_mul' g h := funext fun i => map_mul (U.evaluate c i).rangeRestrict g h

theorem value (g : (U.base c).ker) (i : V.Names) (x : Batch V.label i) :
    ((U.profiles c g i).val x).val = U.point c g.val x.val := rfl

theorem injective : Function.Injective (U.profiles c) := by
  intro x y e
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact (MonoidHom.mem_ker.mp x.property).trans (MonoidHom.mem_ker.mp y.property).symm
  change U.point c x.val = U.point c y.val
  apply Equiv.ext
  intro t
  rw [← U.value c x (V.label t) ⟨t,rfl⟩,e,U.value]

theorem onto : Function.Surjective (U.profiles c) := by
  intro z
  choose f hf using fun i => (U.evaluate c i).rangeRestrict_surjective (z i)
  let p := fun i => U.point c (f i).val
  have ok (i) : U.Compatible 1 (p i) := by
    have t := U.valid c (f i).val
    rwa [MonoidHom.mem_ker.mp (f i).property] at t
  have mem : ((1 : G),patch ok) ∈ U.single c :=
    ⟨patch_ok ok,fun i => (U.checked c (f i).val i).congr (agreement ok i)⟩
  let g : (U.base c).ker := ⟨⟨_,mem⟩,rfl⟩
  refine ⟨g,?_⟩
  funext i
  rw [← hf]
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Subtype.ext
  change patch ok x.val = p i x.val
  rw [patched,x.property]

def split : (U.base c).ker ≃* (∀ i, U.slot c i) :=
  MulEquiv.ofBijective (U.profiles c) ⟨U.injective c,U.onto c⟩

def independentKernel : Extension (fun i => ↥(U.slot c i)) (U.base c) where
  shift := (U.base c).ker.subtype.comp (U.split c).symm.toMonoidHom
  inj := Subtype.val_injective.comp (U.split c).symm.injective
  fiber g := by
    constructor
    · intro h
      let y : (U.base c).ker := ⟨g,h⟩
      exact ⟨U.split c y,congrArg Subtype.val ((U.split c).symm_apply_apply y)⟩
    rintro ⟨x,rfl⟩
    exact ((U.split c).symm x).property

def action : PointAction (U.independentKernel c) where
  names := U.names
  perm := U.point c
  transport h := (U.valid c h).move
  onBatch i := (U.slot c i).subtype
  faithful _ := Subtype.val_injective
  shifts x i t := by
    have eq : U.profiles c ((U.split c).symm x) = x := (U.split c).apply_symm_apply _
    exact (U.value c ((U.split c).symm x) i t).symm.trans
      (congrArg (fun z => ((z i : U.slot c i).val t).val) eq)

end Base
end QIso.Glue.Family
