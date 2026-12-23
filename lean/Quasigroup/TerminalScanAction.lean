import Quasigroup.TerminalScanSection

/-! Choose the product action by a computable lift of each pair. Elements with the same two projections act alike on a board that kills their common kernel. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000
namespace Section
variable (p : Section D π back) (fix : B.Fixed (D ⊓ π.ker))

include fix in
theorem agree {g h : G} (e : paired π D g = paired π D h) :
    MulAction.toPermHom G B.X g = MulAction.toPermHom G B.X h := by
  have k : g⁻¹*h ∈ D ⊓ π.ker := by
    rw [←Separation.kernel,MonoidHom.mem_ker,map_mul,map_inv,e,inv_mul_cancel]
  apply Equiv.ext
  intro x
  have a := congrArg (fun y => g • y) (fix _ k x)
  simpa only [←mul_smul,mul_inv_cancel_left] using a.symm

def actionAt (z : (G ⧸ D) × C) : Equiv.Perm B.X :=
  Quotient.lift (fun g => MulAction.toPermHom G B.X (lift π back z.2 g)) (by
    intro x y e
    have s : (QuotientGroup.mk x : G ⧸ D) = QuotientGroup.mk y := Quotient.sound e
    apply agree fix
    rw [p.lifted,p.lifted,s]) z.1

theorem realizes (g : G) : p.actionAt fix (paired π D g) = MulAction.toPermHom G B.X g := by
  change MulAction.toPermHom G B.X (lift π back (π g) g) = _
  exact agree fix (p.lifted (π g) g)

def product : (G ⧸ D) × C →* Equiv.Perm B.X where
  toFun := p.actionAt fix
  map_one' := by
    rw [←map_one (paired π D),p.realizes,map_one]
  map_mul' x y := by
    obtain ⟨g,rfl⟩ := Separation.onto π D p.onto x
    obtain ⟨h,rfl⟩ := Separation.onto π D p.onto y
    rw [←map_mul,p.realizes,p.realizes,p.realizes,map_mul]

end Section

end QIso.TerminalScan

