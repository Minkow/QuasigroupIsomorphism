import Quasigroup.BatchSliceChoose

/-! Move from the coordinate lists to one actual lift in the given fibre. Both acceptance and rejection are exact for the unary restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchSlice
open Equiv Glue Glue.Active Glue.Active.System
universe u v w t r
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I}
    {G : Type t} [Group G] {H : Type r} [Group H]
    {π : H →* G} {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 10500
variable [DecidableEq J] {g : H} {L : List (Atom K strip)}
    (m : Local D B A) (h : Exact D B g L)
variable (rows : List J) (er : ∀ j, j ∈ rows)
    [DecidableEq I] [∀ i, DecidableEq (K i)]
    (dom : ∀ i, List (K i)) (ed : ∀ i x, x ∈ dom i)
variable (points : List I) (ep : ∀ i, i ∈ points)

def liftOne (D : Extension K π) (g : H) (L : List (Atom K strip)) : Option H :=
  (choose points (options rows dom L)).map (fun x => g*D.shift x)

include ep m h er ed

theorem sound {r : H} (e : liftOne rows dom points D g L = some r) :
    π r = π g ∧ r ∈ D.unaryTest B := by
  obtain ⟨x,b,rfl⟩ := Option.map_eq_some_iff.mp e
  exact ⟨by rw [map_mul,D.projected,mul_one],
    (product_iff m h rows er dom ed x).mpr (chosen points ep _ b)⟩

theorem negative : liftOne rows dom points D g L = none ↔
    ¬ ∃ u, π u = π g ∧ u ∈ D.unaryTest B := by
  rw [liftOne,Option.map_eq_none_iff,empty_iff points ep]
  apply not_congr
  constructor
  · rintro ⟨x,e⟩
    exact ⟨g*D.shift x,by rw [map_mul,D.projected,mul_one],
      (product_iff m h rows er dom ed x).mpr e⟩
  rintro ⟨u,e,p⟩
  obtain ⟨x,rfl⟩ := (D.adjust _ _).mp e.symm
  exact ⟨x,(product_iff m h rows er dom ed x).mp p⟩

end QIso.BatchSlice

