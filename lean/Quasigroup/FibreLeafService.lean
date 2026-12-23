import Quasigroup.FibreDriveRun
import Quasigroup.FibreLinkSupply

/-! The remaining semantic services choose individual entry cosets and terminal data. The caller supplies a charged color procedure. All lifts along group maps in the recursion are supplied by the driver from its list of generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLeaf
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
open FibreDrive

variable {M : ℕ}

def semantic {F : Call V a b O} (s : FibreLink.Space V a b O) (r : FibreMeter.Rate)
    (colors : ∀ {C : Call V a b O}, FibreAction.Frame C M → FibreMeter.Colors C.G r s.l.slots) :
    Service F X n k M where
  l := s.l
  rate := r
  ask {C} t D _ i :=
    FibreMeter.Request.run t D.A ⟨s.cap C i,fun g L x y => r.idle ((FibreLink.graph C i).semantic g L x y),
      (FibreLink.graph C i).sound,colors D⟩
  last _ _ _ _ _ _ := ⟨Classical.choice (available _),0,Nat.zero_le _⟩

def derive (v : Service C X n k M) (t : Input C X n k) (D : FibreAction.Frame C M) :
    Σ r : ℕ, {x // C.Run false r x} :=
  let a := FibreDrive.run t v D
  ⟨a.nodes,reply a.state,a.run⟩

end QIso.FibreLeaf

