import Quasigroup.OldAction

/-! Intersecting the tests for one batch at a time defines the
initial subgroup of independent lifts. -/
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

def single : Subgroup (G × Perm α) where
  carrier := {z | U.Compatible z.1 z.2 ∧ ∀ i : V.Names, Test P P c c z.2 (V.row {i})}
  one_mem' := ⟨U.identity,fun _ => Test.localize (Global.refl P c) _⟩
  mul_mem' := by
    rintro ⟨g,p⟩ ⟨h,q⟩ ⟨hp,tp⟩ ⟨hq,tq⟩
    refine ⟨hp.mul hq,fun i => (tq i).trans ?_⟩
    rw [hq.maps]
    exact tp _
  inv_mem' := by
    haveI : Nonempty α := ⟨V.H.present.choose⟩
    rintro ⟨g,p⟩ ⟨hp,tp⟩
    refine ⟨hp.inv,fun i => ?_⟩
    obtain ⟨j,rfl⟩ := (U.names.ρ g).surjective i
    have k := (tp j).symm
    rw [hp.maps] at k
    exact k

def base : U.single c →* G := (MonoidHom.fst G (Perm α)).comp (U.single c).subtype
def point : U.single c →* Perm α := (MonoidHom.snd G (Perm α)).comp (U.single c).subtype

theorem valid (z : U.single c) : U.Compatible (U.base c z) (U.point c z) := z.property.1

theorem checked (z : U.single c) (i : V.Names) :
    Test P P c c (U.point c z) (V.row {i}) := z.property.2 i

theorem fixed (z : (U.base c).ker) (x : α) :
    V.label (U.point c z.val x) = V.label x := by
  rw [(U.valid c z.val).move,MonoidHom.mem_ker.mp z.property,map_one,Perm.one_apply]

theorem old_fixed (z : (U.base c).ker) (x : α) (h : x ∈ V.H.S) :
    U.point c z.val x = x := by
  have t := (U.valid c z.val).const ⟨x,(V.at_zero x).mpr h⟩
  rw [MonoidHom.mem_ker.mp z.property,map_one] at t
  exact t

def evaluate (i : V.Names) : (U.base c).ker →* Perm (Batch V.label i) where
  toFun z := (U.point c z.val).subtypeEquiv (fun x => by rw [U.fixed])
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl
  map_mul' _ _ := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl

abbrev slot (i : V.Names) := (U.evaluate c i).range

instance trivial : Subsingleton (U.slot c V.zero) := by
  have unit (x : U.slot c V.zero) : x = 1 := by
    obtain ⟨p,y,h⟩ := x
    apply Subtype.ext
    apply Equiv.ext
    intro t
    change p t = t
    rw [← h]
    exact Subtype.ext (U.old_fixed c y _ ((V.at_zero _).mp t.property))
  exact ⟨fun x y => (unit x).trans (unit y).symm⟩

end Base
end QIso.Glue.Family
