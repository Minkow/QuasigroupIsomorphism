import Quasigroup.LayerRun

/-! Existence of a derivation at all inputs. This is a semantic
totality theorem over exact coset operations. -/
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

theorem ready_run (C : Call V a b O) (ready : C.Ready) : ∃ n w, C.Run true n w := by
  by_cases pos : 1 < C.activeSize
  · by_cases full : C.A.Full
    · by_cases leaf : entire C.K
      · obtain ⟨w,hw⟩ := (C.terminal ready full leaf).exists_return
        exact ⟨_,_,.leaf ready pos full leaf hw⟩
      let s := C.divide ready full
      obtain ⟨m,w,h⟩ := ready_run s.top s.ready_top
      cases w with
      | no => exact ⟨_,_,.noTop s pos leaf h⟩
      | yes u S =>
        obtain ⟨r,rfl⟩ := s.L.onto u
        have ok := Reply.contains h.correct
        obtain ⟨n,y,k⟩ := ready_run (s.bottom r ok) (s.ready_bottom r ok)
        exact ⟨_,_,.both s pos leaf r ok S h k⟩
    by_cases unary : (C.D.unaryTest C.B).Nonempty
    · obtain ⟨p⟩ := C.take_unary unary
      by_cases good : p.next.B.projected.Nonempty
      · obtain ⟨t⟩ := p.next.take_base good
        obtain ⟨n,y,k⟩ := ready_run t.next t.available
        exact ⟨_,_,.unary ready pos full p (.project t k)⟩
      exact ⟨_,_,.unary ready pos full p (.noBase good)⟩
    exact ⟨_,_,.noUnary ready pos full unary⟩
  have done := le_antisymm (not_lt.mp pos) (show 1 ≤ C.activeSize from Nat.card_pos)
  exact ⟨_,_,.unit ready done (⊤ : Subgroup C.H) (Subgroup.closure_eq _)⟩
termination_by C.activeSize
decreasing_by
  · exact (children pos leaf).1.2
  · exact (children pos leaf).2.2
  · exact p.decrease full

theorem solve : ∃ n w, C.Run false n w := by
  by_cases ok : C.B.projected.Nonempty
  · obtain ⟨p⟩ := C.take_base ok
    obtain ⟨n,w,t⟩ := p.next.ready_run p.available
    exact ⟨_,_,.project p t⟩
  exact ⟨_,_,.noBase ok⟩

end Call
end QIso.Glue.Family
