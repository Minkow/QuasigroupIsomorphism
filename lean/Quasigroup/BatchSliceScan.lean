import Quasigroup.BatchSliceGrid

/-! One scan at a prescribed representative gives both projection decisions. Its row predicate may be supplied by any correct implementation. -/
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
variable [Finite I] [Finite J] [∀ i, Finite (K i)]
    (m : Local D B A) (g : H)

structure Test (B : Extension.Tests π J) where
  run : H → J → Bool
  ok : ∀ h j, run h j = true ↔ B.ok h j

def logical (B : Extension.Tests π J) : Test B :=
  ⟨fun h j => decide (B.ok h j),fun _ _ => decide_eq_true_iff⟩

structure Sheet (D : Extension K π) (B : Extension.Tests π J) (g : H)
    (strip : J → Finset I) where
  good : List (Atom K strip)
  valid : Exact D B g good

def scan (D : Extension K π) (strip : J → Finset I) (q : Test B) (g : H) :
    Sheet D B g strip :=
  ⟨cache D q.run g (list _),cache_ok D B q.run q.ok g _ present⟩

variable {g} (s : Sheet D B g strip)

def base := pass (list J) s.good

def pick := liftOne (list J) (fun i => list (K i)) (list I) D g s.good

def coords := options (list J) (fun i => list (K i)) s.good

include m

omit [Finite I] [∀ i, Finite (K i)] in
theorem base_iff : base s = true ↔ g ∈ B.projected :=
  pass_iff m s.valid _ present

theorem lift_ok {r : H} (e : pick s = some r) : π r = π g ∧ r ∈ D.unaryTest B :=
  sound m s.valid _ present _ (fun _ => present) _ present e

theorem denied : pick s = none ↔ ¬ ∃ u, π u = π g ∧ u ∈ D.unaryTest B :=
  negative m s.valid _ present _ (fun _ => present) _ present

omit [Finite I] in
theorem axes (rep : g ∈ D.unaryTest B) (i : I) (z : K i) :
    z ∈ coords s i ↔ z ∈ A.unary i :=
  kernel m s.valid _ present _ (fun _ => present) rep i z

end QIso.BatchSlice

