import Quasigroup.BatchBaseOld
import Quasigroup.PointCodePacket

/-! A plan implies that the displayed old coset is nonempty. Read that coset from the sheet, independently of the representative used to build the plan. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchBase
open Equiv Short Schreier Glue Geometry Outline Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c k l : ℕ} {ε : ℝ}
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 380000
open Follow
variable {V W : Type u} [Add V] [Add W]
    {A : Profile P V} {B : Profile Q W} (a : Place A H H') (b : Place B K K')
    (o : Sheet H K) (p : Plan A B (a.gate b o))

omit [Fintype δ]
include p in
theorem live : o.data.out.isSome = true := by
  obtain ⟨_,⟨_,⟨_,m,_⟩,_⟩,_⟩ := p.old
  cases e : o.data.out with
  | some _ => rfl
  | none => simp [e] at m

def hit (p : Plan A B (a.gate b o)) : Carry.Hit o :=
  let z := o.data.out.get (live a b o p)
  ⟨z.1,z.2,(Option.some_get _).symm⟩

def old : p.GroupOf →* (hit a b o p).group :=
  ((push a).comp p.base.old).codRestrict _ fun g => supports a b o p _ g.1

theorem old_eq (x : p.GroupOf) (y : A.Root) :
    (old a b o p x).val (a.i y.val) = a.i (p.base.old x y).val :=
  here a _ _

theorem visible :
    Function.Injective ((old a b o p).prod (A.linear.comp (MonoidHom.snd _ _))) := by
  intro x y e
  have h := congrArg Prod.snd e
  apply p.faithful
  refine Prod.ext (injective a ?_) h
  exact congrArg (fun z => z.1.val) e

end QIso.BatchBase

