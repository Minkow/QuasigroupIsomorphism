import Quasigroup.FibreGateTransport

/-! A successful transport fixes a common left translate of a subgroup. Each row may use a different lift in it. An empty transport makes the entire initial cell empty because the row family is nonempty. -/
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

def Target (B : Extension.Tests π J) (r : H) (S : List H) (g : π.range) :=
  ∀ j, ∃ h, π.rangeRestrict h = g ∧ h ∈ coset r (groupOf S) ∧ B.ok h j

variable [Fintype X] [Nonempty J] (M : Tags D X) (S : List H)
    (i j : I) (x y : X) (all : groupOf S = ⊤)

include all
theorem success {r : H} (e : locate M S i j x y = some r) (g : π.range) :
    M.Cell B 0 i j x y g.val ↔ Target B r (keys M S i j) g := by
  rw [M.start B]
  constructor
  · intro h k
    obtain ⟨a,v,w,p⟩ := h k
    exact ⟨_,Subtype.ext v.1,(found M S i j x y all e _).mp ⟨v.2,w.2⟩,p⟩
  · intro h k
    obtain ⟨a,v,w,p⟩ := h k
    obtain ⟨l,t⟩ := (found M S i j x y all e _).mpr w
    have z : π a = g.val := congrArg Subtype.val v
    exact ⟨_,⟨z,l⟩,⟨z,t⟩,p⟩

theorem denied (e : locate M S i j x y = none) (g : π.range) :
    ¬ M.Cell B 0 i j x y g.val := by
  intro h
  obtain ⟨k⟩ := ‹Nonempty J›
  obtain ⟨a,v,w,_⟩ := M.initial B h k
  exact missed M S i j x y all e ⟨a,v.2,w.2⟩

end QIso.FibreGate

