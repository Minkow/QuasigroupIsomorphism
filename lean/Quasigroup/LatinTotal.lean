import Quasigroup.LatinSifts

/-! Sum costs over the very same normalized queries used by the algorithm. There is no assumption about how many calls succeed. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
variable {n : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n)
namespace Mode
variable (m : Mode) (C : Provider (Fin n))

abbrev Cost (n : ℕ) := Table (Fin n) → Table (Fin n) → ℕ

def ask (f : Cost n) (e : Entry (Fin n)) :=
  let d := standard n
  f (normalized d P a) (normalized d (rotate d Q e.1) e.2)

def total (f : Cost n) := ((m.menu (standard n)).map (ask P Q a f)).sum

theorem total_le {f : Cost n} {t : ℕ} (b : ∀ R S, f R S ≤ t) :
    m.total P Q a f ≤ m.calls n*t := by
  rw [← size]
  exact Miller.Count.sum _ _ (fun e _ => b _ _)

def nodes (P Q : Table (Fin n)) := (Miller.solve P Q).nodes
def leaves (P Q : Table (Fin n)) := (Miller.solve P Q).leaves

theorem classic_spec [NeZero n] :
    m.Specification P Q (m.solve P Q a (classic n)) ∧
    m.sifts P Q a (classic n) ≤ m.ceiling n ∧
    m.total P Q a nodes ≤ m.calls n*((n+1)*n^(n.log2+1)) ∧
    m.total P Q a leaves ≤ m.calls n*n^(n.log2+1) :=
  ⟨m.correct _ _ _ _,m.compression _ _ _ _ classic_short,
    m.total_le _ _ _ (fun R S => (Miller.specification R S).2.2.2),
    m.total_le _ _ _ (fun R S => (Miller.specification R S).2.2.1)⟩

end Mode

end QIso.Latin

