import Quasigroup.FibreResidualAction
import Quasigroup.WordSection

/-! The domain of the section is the evaluation image of the annihilator. Its value is the quotient class. This construction requires no equivariant choice of representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

variable [DecidableEq I] [DecidableEq J] (d : ℕ)

def effect : DistribMulAction (U.answer S d) (Rest L d) where
  smul b x := U.representation S d b x
  one_smul x := by change U.representation S d 1 x = _; rw [map_one]; rfl
  mul_smul b c x := by change U.representation S d (b*c) x = _; rw [map_mul]; rfl
  smul_add g := map_add (U.representation S d g)
  smul_zero g := map_zero _

def relates (L : Rows (ZMod p) E strip) (d : ℕ) (X : Probe L → ZMod p) (y : Rest L d) :=
  ∃ x ∈ Clear L d, pack x = X ∧ (Image L).mkQ x = y.val

def sectionMap : letI := Adic.perm (perm U S d) (ZMod p)
    letI := effect U S d
    Tensor.Section (U.answer S d) (Probe L → ZMod p) (Rest L d) := by
  letI := Adic.perm (perm U S d) (ZMod p)
  letI := effect U S d
  refine ⟨relates L d,⟨0,(Clear L d).zero_mem,funext fun q => map_zero q.val,map_zero _⟩,
    ?_,?_,?_,?_⟩
  · rintro _ y _ z ⟨x,hx,rfl,e⟩ ⟨a,ha,rfl,f⟩
    exact ⟨x-a,(Clear L d).sub_mem hx ha,funext fun q => map_sub q.val x a,
      by rw [map_sub,e,f]; rfl⟩
  · rintro g _ y ⟨x,hx,rfl,e⟩
    have hz : y = cls (Clear L d) (Image L) x hx := Subtype.ext e.symm
    subst y
    exact ⟨rows U S d g x,(U.motion S (U.choose S d g)).annihilator hx,
      pack_move U S d g x,rfl⟩
  · rintro _ y z ⟨x,_,rfl,e⟩ ⟨a,_,h,t⟩
    obtain rfl := injective h
    exact Subtype.ext (e.symm.trans t)
  · intro y
    obtain ⟨x,hx,rfl⟩ := representative _ _ y
    exact ⟨_,x,hx,rfl,rfl⟩

def patch : letI := effect U S d
    Patch (U.answer S d) (Rest L d) := by
  letI := effect U S d
  refine ⟨fun g y => U.value S d g = y,fun g => ⟨_,rfl,fun _ h => h.symm⟩,?_⟩
  rintro b c _ _ rfl rfl
  exact U.cocycle S d b c

end QIso.FibreResidual

