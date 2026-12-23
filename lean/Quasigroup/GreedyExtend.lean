import Quasigroup.GreedyGraph

/-! Every valid intermediate graph admits a full extension. Restricting first projection to the graph gives the injective map needed for finite character extension. -/
set_option autoImplicit false
namespace QIso.Fourier.Greedy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {n : ℕ} [NeZero n]
variable {R : Rows A n} (V : Good R)

open Shifts

def Extends (f : A →+ ZMod n) (R : Rows A n) := ∀ u ∈ R, f u.1 = u.2

namespace Good

def first : V.group →+ A :=
  (AddMonoidHom.fst _ _).comp V.group.subtype

def second : V.group →+ ZMod n :=
  (AddMonoidHom.snd _ _).comp V.group.subtype

omit [NeZero n] in
theorem faithful : Function.Injective V.first :=
  fun a c h => Subtype.ext (V.unique a.property c.property h)

include V in
theorem full [Fintype A] [Module (ZMod n) A] : ∃ f : A →+ ZMod n, Extends f R := by
  letI : Fintype V.group := Fintype.ofFinite _
  obtain ⟨χ,h⟩ := detect V.first V.faithful ((primitive n).compAddMonoidHom V.second)
  refine ⟨row n χ,fun u e => ?_⟩
  exact primitive_inj ((eval_row χ _).trans (h ⟨u,e⟩))

end Good

end QIso.Fourier.Greedy

