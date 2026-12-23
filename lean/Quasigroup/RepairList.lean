import Quasigroup.CosetQuery

/-! Use the answer of one correction to recover a representative
and the zero kernel. For each approximate generator use only
the representative of its correction. -/
set_option autoImplicit false
namespace QIso.Repair
open Schreier
universe u v
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]

def adjust (fix : M → State G) (err : G → M) (t : G) :=
  ((fix (-err t)).map Prod.fst).getD 1 * t

def restore (fix : M → State G) (err : G → M) (w : M) : State G → State G
  | none => none
  | some (u,S) => (fix (w-err u)).map (fun y => (y.1*u,S.map (adjust fix err) ++ y.2))

theorem length (fix : M → State G) (err : G → M) (w : M) (u : G) (S : List G)
    {n : G} {Y : List G} (e : fix (w-err u) = some (n,Y)) :
    ∃ R, restore fix err w (some (u,S)) = some (n*u,R) ∧ R.length = S.length + Y.length := by
  rw [restore,e]
  exact ⟨_,rfl,by simp⟩

end QIso.Repair
