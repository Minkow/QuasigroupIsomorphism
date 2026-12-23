import Quasigroup.ExplicitPositionMethods
import Quasigroup.TerminalBoard

/-! Use the actual right action on the final board. The original action can couple the two factors on every restricted subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
open Shifts
variable {I : Type v} [Fintype I] {A : I → Axis.{u}} {C F G : Type w}
    [Group C] [Group F] [Group G] {a n d m : ℕ}
    {Y : Type z} [MulAction G Y] [Finite Y] [DecidableEq Y] {V : List Y}
    {N : Subgroup G} {B : Board G} {e k : ℕ}
namespace Uniform
variable (L : Uniform.{u,v,w,w} C A a n) (b : Budget A a d)
    (π : G →* F × C) (onto : Function.Surjective π) (kernel : π.ker ≤ N)
    (r : Board.Route B N e k) (h : r.last.degree ≤ n)

def right := Board.byRight (b := r.last) (Board.descends π onto kernel r.fixed).choose

def terminal :
    letI := right π onto kernel r
    Model C r.last.X A a := by
  letI := right π onto kernel r
  exact L.useOn h

abbrev Inputs :=
  letI := right π onto kernel r
  Model.Supply (L.terminal π onto kernel r h) b ℕ

def reference : L.Inputs b π onto kernel r h :=
  letI := right π onto kernel r
  (L.terminal π onto kernel r h).baseline b ℕ

variable (sz : Nat.card Y ≤ m) (baseG : Sims.Base (⊤ : Subgroup G) V)
    {S : List G} (gen : groupOf S = ⊤)

def restore (D : L.Inputs b π onto kernel r h) (data : r.need) : B.Answer := by
  letI := right π onto kernel r
  let f := (MonoidHom.snd F C).comp π
  exact r.finish π onto kernel (Sims.member V m) (Sims.decides sz baseG) S gen
    (D.methods f V m) (D.valid f V m sz baseG) data

theorem checked (D : L.Inputs b π onto kernel r h) (data : r.need) :
    (reply (L.restore b π onto kernel r h sz baseG gen D data).val).Correct B.Match :=
  (L.restore b π onto kernel r h sz baseG gen D data).property

end Uniform

end QIso.ExplicitPosition

