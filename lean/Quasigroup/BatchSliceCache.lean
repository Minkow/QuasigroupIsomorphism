import Quasigroup.BatchSlicePin

/-! A single list stores the successful pairs of a row and one assignment on that row. Each pair is tested only once for a given lift. All later projections use this list. -/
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

abbrev Atom (K : I → Type v) (strip : J → Finset I) := Σ j, Tuple K (strip j)

def label (D : Extension K π) (g : H) (u : Atom K strip) : H :=
  g * D.shift (extend (strip u.1) u.2)

def cache (D : Extension K π) (q : H → J → Bool) (g : H) (L : List (Atom K strip)) :=
  L.filter fun u => q (label D g u) u.1

def Exact (D : Extension K π) (B : Extension.Tests π J) (g : H) (L : List (Atom K strip)) :=
  ∀ u, u ∈ L ↔ B.ok (label D g u) u.1

theorem cache_ok (D : Extension K π) (B : Extension.Tests π J)
    (q : H → J → Bool) (ok : ∀ h j, q h j = true ↔ B.ok h j)
    (g : H) (L : List (Atom K strip)) (all : ∀ u, u ∈ L) :
    Exact D B g (cache D q g L) := by
  intro u
  rw [cache,List.mem_filter,ok,and_iff_right (all u)]

def has [DecidableEq J] (L : List (Atom K strip)) (j : J) :=
  L.any (fun u => decide (u.1 = j))

def fits [DecidableEq J] [DecidableEq I] [∀ i, DecidableEq (K i)]
    (L : List (Atom K strip)) (i : I) (z : K i) (j : J) :=
  L.any (fun u => decide (u.1 = j) &&
    if a : i ∈ strip u.1 then decide (u.2 ⟨i,a⟩ = z) else true)

end QIso.BatchSlice

