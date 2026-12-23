import Quasigroup.FibreNodeTags
import Quasigroup.PositionTour

/-! Find the coset realizing the two prescribed marks. The search runs on ordered pairs of marks. It also handles a repeated source with incompatible targets. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGate
open Short Schreier Glue Glue.Active Equiv FibreNode
universe u
variable {I G H J X : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} (B : Extension.Tests π J)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 370000

def Pair (M : Tags D X) (i j : I) (x y : X) (g : H) :=
  M.tag i g = x ∧ M.tag j g = y

variable [Fintype X] (M : Tags D X) (S : List H)
    (i j : I) (x y : X) (all : groupOf S = ⊤)

def action : MulAction H X :=
  letI := Perm.applyMulAction X
  MulAction.compHom X M.move

def locate : Option H :=
  letI := action M
  Position.locate S (M.root i,M.root j) (x,y)
def keys : List H :=
  letI := action M
  Position.generators S (M.root i,M.root j)

include all in
theorem missed (e : locate M S i j x y = none) : ¬∃ g, Pair M i j x y g := by
  letI := action M
  rintro ⟨g,p,q⟩
  exact (Position.missed S).mp e ⟨g,by rw [all]; trivial,Prod.ext p q⟩

include all in
theorem found {g : H} (e : locate M S i j x y = some g) (u : H) :
    Pair M i j x y u ↔ u ∈ coset g (groupOf (keys M S i j)) := by
  letI := action M
  let z := (M.root i,M.root j)
  have v : g • z = (x,y) := (Position.found S e).2
  change Pair M i j x y u ↔ g⁻¹*u ∈ groupOf (Position.generators S z)
  rw [Position.stab,all,top_inf_eq]
  change _ ↔ (g⁻¹*u) • z = z
  rw [mul_smul,inv_smul_eq_iff,v]
  exact ⟨fun p => Prod.ext p.1 p.2,fun p => Prod.mk.inj p⟩

theorem length : (keys M S i j).length ≤ 2*S.length * (Nat.card X)^2 := by
  letI := action M
  rw [sq,←Nat.card_prod,Nat.card_eq_fintype_card]
  exact Position.gen_bound S _

end QIso.FibreGate

