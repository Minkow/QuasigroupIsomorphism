import Quasigroup.PlotRelabel

/-! Merge tables of the same shape into a single joint color. Projection retrieves every restriction and commutes with the candidate substitution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {t : Shape.{u}} {Z : Type v}
open Restore
namespace Formula

variable {J : Type w} {Y : J → Type v}
  (f : ∀ i, Cell s → Y i) (g : ∀ i, Cell t → Y i)
  {F : Formula (∀ i, Y i) s}

def joint (x : Cell s) (i : J) := f i x

def member (F : Formula (∀ i, Y i) s) (i : J) := map (fun z => z i) F

theorem valid_member (h : F.Valid (joint f)) (i : J) :
    (member F i).Valid (f i) :=
  post (fun z : ∀ j, Y j => z i) h

theorem member_push (e : Move s t) (i : J) :
    member (F.push e) i = (member F i).push e :=
  map_push _ e F

theorem all_members (e : Move s t) (h : F.Valid (joint f)) :
    (F.push e).evaluate = joint g ↔ ∀ i x, g i (e.act x) = f i x := by
  rw [check_exact h]
  exact ⟨fun v i x => congrFun (v x) i,fun v x => funext (fun i => v i x)⟩

theorem jointly (e : Move s t) (h : F.Valid (joint f)) :
    (F.push e).evaluate = joint g ↔ ∀ i, ((member F i).push e).evaluate = g i := by
  rw [all_members f g e h]
  exact forall_congr' fun i => (check_exact (valid_member f h i) e (g i)).symm

universe a
variable {A : Type a} (pool : A → Formula Z t)
  (Q : Formula Z s) (u : Cell s → Z) (v : Cell t → Z)

def eligible (e : Move s t) := ∃ i, (pool i).evaluate = v ∧ Q.push e = pool i

theorem screen (j : Q.Valid u)
    (complete : ∀ e : Move s t, (∀ x, v (e.act x) = u x) → ∃ i, Q.push e = pool i)
    (e : Move s t) : eligible pool Q v e ↔ ∀ x, v (e.act x) = u x := by
  rw [← check_exact j e]
  constructor
  · rintro ⟨i,h,a⟩
    rwa [a]
  intro k
  obtain ⟨i,h⟩ := complete e ((check_exact j e v).mp k)
  exact ⟨i,h ▸ k,h⟩

end Formula

end QIso.Plot

