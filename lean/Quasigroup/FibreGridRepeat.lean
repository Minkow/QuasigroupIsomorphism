import Quasigroup.FibreGridAdvance

/-! Iterate the refinement on finite tables. The cost recurrence adds a page per round and one final diagonal search. The old page is evaluated once in the successor branch. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGrid
open Short Schreier Glue Equiv Consistency Records Sweep FibreLink FibreMeter
universe u
variable {G I X : Type u} [Group G] {b : ℝ}
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 370000

open FibreNode FibreMeet Glue.Active
variable {H J : Type u} [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} {B : Extension.Tests π J}
    [Fintype I] [∀ i, IsSimpleGroup (T i)] {na : ∀ i, Diagonal.Nonabelian (T i)}
    [Finite X] {M : Route D na X} {s : ℕ}
open FibreAction
variable {l : Limits} {r : Rate} [Finite G]
namespace Engine
variable (E : Engine π.range I X l r b)
    (L : Data π.range I X) (h : Valid B M s L)

variable {p : ℝ}
def repeatFrom (E : Engine π.range I X l r b) (start : Page B M 0 p) :
    ∀ d : ℕ, Page B M d (p + d*(count I X * price l r))
  | 0 => ⟨start.raw,start.ok,start.cost,by simpa using start.paid⟩
  | d+1 =>
    let prev := repeatFrom E start d
    let fresh := E.advance prev.raw prev.ok
    ⟨fresh.raw,fresh.ok,prev.cost+fresh.cost,by
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc]
      exact add_le_add prev.paid fresh.paid⟩

def total (p : ℝ) (I X : Type u) (l : Limits) (r : Rate) (d : ℕ) :=
  p + d*(count I X * price l r) + price l r

structure Out (P : G → Prop) (b : ℝ) extends Result G b where
  ok : (reply state).Correct P

def compute (start : Page B M 0 p) (d : ℕ) :
    Out (fun g : π.range => (Route.last D na B d).covers g.val) (total p I X l r d) :=
  let lastPage := E.repeatFrom start d
  let a := E.finish lastPage.raw lastPage.ok
  ⟨⟨a.state,lastPage.cost+a.spent,by rw [Nat.cast_add]; exact add_le_add lastPage.paid a.paid⟩,
    a.correct⟩
end Engine

end QIso.FibreGrid

