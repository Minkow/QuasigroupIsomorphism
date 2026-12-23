import Quasigroup.FibreLiftBase

/-! For a parameter in the projection of the unary restriction, start with any lift. One scan followed by independent choices gives a legal lift with exactly that parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLift
open Short Glue Schreier
universe u v w t r
variable {H : Type u} [Group H] {G : Type v} [Group G] {π : H →* G} {P : Set H}
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 15200
open Active BatchSlice Finset
variable {I : Type w} [Fintype I] {K : I → Type t} [∀ i, Group (K i)]
    {J : Type r} {strip : J → Finset I}
    {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}
variable [∀ i, Finite (K i)] (s : Section π)
variable [Finite J] (m : Local D B A) (motion : D.Respects) (q : Test B)

def obtainOne (s : Section π) (m : Local D B A) (q : Test B) (y : G)
    (h : y ∈ π '' D.unaryTest B) : {x // x ∈ D.unaryTest B ∧ π x = y} := by
  let g := seed s y h
  have e : π g = y := seed_ok s _ h
  let u := scan D strip q g
  cases t : pick u with
  | none =>
    have bad := (denied m u).mp t
    apply False.elim
    apply bad
    obtain ⟨x,a,p⟩ := h
    exact ⟨x,p.trans e.symm,a⟩
  | some x =>
    have z := lift_ok m u t
    exact ⟨x,z.2,z.1.trans e⟩

def unary : Data π (D.unaryTest B) where
  closed := D.unary_closed B motion
  recover y h := (obtainOne s m q y h).val
  correct y h := (obtainOne s m q y h).property
  extra a _ := singles D (coords (scan D strip q a))
  kernel a ha := kernel_iff D _ A.unary (axes m (scan D strip q a) ha) a
    (fun x => (m.unary_fiber a ha x).trans (A.unary_product _))

theorem unary_length {M : ℕ} (cap : ∀ i, Nat.card (K i) ≤ M)
    (a : H) (h : a ∈ D.unaryTest B) :
    ((unary s m motion q).extra a h).length ≤ Nat.card I * M := by
  apply length
  intro i
  exact (List.length_filter_le _ _).trans ((BatchSlice.size (K i)).trans_le (cap i))

end QIso.FibreLift

