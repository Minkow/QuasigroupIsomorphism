import Quasigroup.LayerCall

/-! Base projection and unary intersection give two different
restrictions. Only the first one guarantees individual row lifts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a : ℕ} {b : V.Names → ℝ}

namespace Call
variable (C : Call V a b O)

structure BasePass (C : Call V a b O) where
  s : Restriction C.D C.B (fun i => MonoidHom.id (C.K i))
  test : C.B.projected = coset s.r s.W
  ready : Model s.smaller s.child C.A

theorem take_base (ok : C.B.projected.Nonempty) : Nonempty C.BasePass := by
  obtain ⟨s,e,m⟩ := C.localRows.project ok
  exact ⟨s,e,m⟩

structure UnaryPass (C : Call V a b O) where
  s : Restriction C.D C.B C.A.emb
  test : C.D.unaryTest C.B = coset s.r s.W

theorem take_unary (ok : (C.D.unaryTest C.B).Nonempty) : Nonempty C.UnaryPass := by
  obtain ⟨s,e,_⟩ := C.localRows.shrink C.moves ok
  exact ⟨s,e⟩

variable {C}

def BasePass.next (p : C.BasePass) : Call V a b O where
  K := C.K
  A := C.A
  keep := C.keep
  G := C.G
  H := p.s.W
  σ := C.σ
  proj := p.s.base
  D := p.s.smaller
  B := p.s.child
  moves := p.s.moves C.moves
  localRows := p.ready.local_rows
  bound := C.bound
  enough := C.enough

theorem BasePass.available (p : C.BasePass) : p.next.Ready := p.ready

def UnaryPass.next (p : C.UnaryPass) : Call V a b O where
  K i := ↥(C.A.unary i)
  A := C.A.cut
  keep := C.keep.restrict C.A.emb (fun _ => Subtype.val_injective)
  G := C.G
  H := p.s.W
  σ := C.σ
  proj := p.s.base
  D := p.s.smaller
  B := p.s.child
  moves := p.s.moves C.moves
  localRows := p.s.local_rows C.localRows
  bound := C.bound.cut C.A
  enough := C.enough

theorem UnaryPass.decrease (p : C.UnaryPass) (bad : ¬C.A.Full) :
    p.next.activeSize < C.activeSize := C.A.decrease bad

end Call
end QIso.Glue.Family
