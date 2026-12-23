import Quasigroup.FollowLocation
import Quasigroup.SweepFold

/-! An order of named orbits for ordinary growth. It certifies generation on the source side alone. The target span is checked by the computation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep
variable {I : Type v} {A : Finset H.Orbits} {B : Finset K.Orbits} {a : Ink α}

structure Guide (H : Stage P) (K : Stage Q) (A : Finset H.Orbits) (B : Finset K.Orbits)
    (a : Ink α) (I : Type v) where
  src : I → H.Orbits
  dst : I → K.Orbits
  list : List I
  fills : H.spanned (list.map src).toFinset = H.spanned A
  labels : ∀ i x y, (mark H K A B).fit x y → a.fit x y → (H.index x = src i ↔ K.index y = dst i)

namespace Guide
variable (d : Guide H K A B a I) (o : Sheet H K)

def paint (o : Sheet H K) (A : Finset H.Orbits) (B : Finset K.Orbits) (a : Ink α) :=
  (o.ink.meet (mark H K A B)).meet a

def extend : Sheet (expand H A) (expand K B) :=
  Names.finish o (paint o A B a) d.src d.dst d.list (H' := expand H A) d.fills (expand K B)

theorem extend_iff (f : Perm α) :
    f ∈ (d.extend o).data.read.accepts ↔
      f ∈ o.data.read.accepts ∧ Rows (expand H A) (expand K B) (paint o A B a) f :=
  Names.finish_iff o (paint o A B a) d.src d.dst (fun i x y h => (d.labels i x y h.1.2 h.2).mp)
    d.list (H' := expand H A) d.fills (expand K B) f

theorem equals :
    (d.extend o).data.read.accepts =
      (o.advance (expand H A) (expand K B) (H.contains A) (mark H K A B)
        (Request.tint a)).rule.accepts := by
  ext f
  rw [extend_iff,Sheet.advance_read]
  exact ⟨fun h => ⟨⟨h.1,trivial⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

theorem passes (f : Perm α) :
    (d.extend o).permits f ↔
      (o.advance (expand H A) (expand K B) (H.contains A) (mark H K A B)
        (Request.tint a)).permits f := by
  rw [Sheet.permits,Sweep.Problem.permits,d.equals]
  rfl

end Guide

end QIso.Follow

