import Quasigroup.FibreArchiveCover
import Quasigroup.LiftGroup

/-! Restrict to the complete preimage of the current subgroup. The kernel generators survive this restriction with exactly the same list length. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArchive
open Short Schreier Glue Glue.Active Glue.Family
universe u
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 19000
namespace Cover
variable (p : Cover X Y)

open Gluing.Patch
variable (W : Subgroup Y)

def inner : p.proj.ker →* (W.comap p.proj) :=
  p.proj.ker.subtype.codRestrict _ fun x => by
    change p.proj x.val ∈ W
    rw [MonoidHom.mem_ker.mp x.property]
    exact W.one_mem

def restrict : (W.comap p.proj) →* W :=
  (p.proj.comp (W.comap p.proj).subtype).codRestrict _ fun x => x.property

theorem inner_range : (⊤ : Subgroup p.proj.ker).map (p.inner W) = (p.restrict W).ker := by
  ext x
  constructor
  · rintro ⟨u,_,rfl⟩
    exact Subtype.ext (MonoidHom.mem_ker.mp u.property)
  intro h
  have a : p.proj x.val = 1 :=
    congrArg (fun w : W => w.val) (MonoidHom.mem_ker.mp h)
  exact ⟨⟨x.val,a⟩,Subgroup.mem_top _,rfl⟩

def below : Cover X W where
  U := W.comap p.proj
  incl := p.incl.comp (W.comap p.proj).subtype
  inj := p.inj.comp Subtype.val_injective
  proj := p.restrict W
  up y := ⟨p.up y.val,by change p.proj (p.up y.val) ∈ W; rw [p.right]; exact y.property⟩
  right y := Subtype.ext (p.right y.val)
  keys := (subgroupList _ p.keys p.kernel).map (p.inner W)
  kernel := by rw [Sims.project,subgroup_gen,p.inner_range]

theorem below_length : (p.below W).keys.length = p.keys.length :=
  (List.length_map _).trans (subgroup_length _ p.kernel)

end Cover

end QIso.FibreArchive

