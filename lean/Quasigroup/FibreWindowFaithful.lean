import Quasigroup.FibreWindowBoard

/-! A base-trivial element fixing every auxiliary orbit is represented by a translation zero on each root coordinate. In particular the new display is faithful, regardless of the kernel on the list of functionals. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open FibreAction
variable [DecidableEq I] (R : Finset I) [Fintype I] [∀ i, Finite (E i)]
    (A : Board G) (B : Board H)

def Separates (N : Kernel E π) (B : Board H) :=
  ∀ i : I, ∃ y : B.X, ∀ z, B.act (N.shift z) y = y ↔ z i = 0

theorem faithful (ha : A.Based) (hb : Separates N B) : (board S R A B).Based := by
  intro g h
  obtain ⟨a,b⟩ := (A.fixes (aux S R B) (S.base R) g).mp h
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective (S.hidden R) g
  have e : π v.val = 1 := ha _ a
  obtain ⟨x,hx⟩ := (N.range _).mp e
  apply (QuotientGroup.eq_one_iff v).mpr
  refine ⟨x,?_,Subtype.ext hx⟩
  funext i
  obtain ⟨y,t⟩ := hb i.val
  obtain ⟨z,hz,m⟩ := fixed S R B v b y
  have w : z i.val = 0 := congrFun hz i
  exact (t x).mp (by rw [hx,←m]; exact (t z).mpr w)

variable {K : I → Type u} [∀ i, Group (K i)] (D : Extension K π) (c : Chart p K)

omit [DecidableEq I] [Fintype I] [Fact p.Prime] in
theorem from_chart (m : Detects D B) : Separates (D.linear c) B := by
  intro i
  obtain ⟨y,h⟩ := m i
  refine ⟨y,fun z => (h (c.encode z)).trans ?_⟩
  change c.e i (z i) = 1 ↔ z i = 0
  rw [←c.zero,(c.e i).injective.eq_iff]

end QIso.FibreWindow

