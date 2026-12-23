import Quasigroup.FibreActionRepresentative

/-! Store a row indexed by each old number. Comparing two new labels then makes two walks through integer tables, without starting orbit tours recursively. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable (B : Board H) (N : Subgroup H)
open Short
variable (L : List H) (p : groupOf L = N)
structure Cache where
  rows : List (ℕ × ℕ)
  correct : ∀ x, Number.read rows (B.index.key x) = rawKey B N L p (name B N x)

@[noinline] def fill : Cache B N L p where
  rows := B.index.rows (rawKey B N L p ∘ name B N) B.labels.entries
  correct x := B.index.lookup _ (B.labels.all x)

theorem filled : (fill B N L p).rows.length = B.degree :=
  Number.count _ _ _

namespace Cache
variable {B N L p} (T : Cache B N L p)

def lookup (z : Classes B N) : ℕ :=
  Quotient.liftOn z (fun x => Number.read T.rows (B.index.key x)) (by
    intro x y e
    have h : name B N x = name B N y := Quotient.sound e
    exact (T.correct x).trans ((congrArg (rawKey B N L p) h).trans (T.correct y).symm))

theorem exact_key (z : Classes B N) : T.lookup z = rawKey B N L p z := by
  obtain ⟨x,rfl⟩ := onto B N z
  exact T.correct x

def index : Number (Classes B N) where
  key := T.lookup
  unique := by
    intro x y e
    rw [T.exact_key,T.exact_key] at e
    exact separate B N L p e

def labels : FlagScan.Deck (Classes B N) :=
  letI := T.index.dec
  push B.labels (name B N) (onto B N)

end Cache
end QIso.FibreAction

