import Quasigroup.LatinDecision
import Quasigroup.CachePacked

/-! Use a single growing array-backed stabilizer table when combining the calls. The output agrees entry for entry with the abstract procedure. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
variable {n : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n)
namespace Mode
variable (m : Mode) (C : Provider (Fin n))

def tagged (n : ℕ) : Point (Fin n) ≃ Fin (3*n) := finProdFinEquiv

def solve := Sims.Cache.finish (tagged n) (m.raw (standard n) P Q a C)

theorem solve_eq : m.solve P Q a C = m.answer (standard n) P Q a C :=
  Sims.Cache.finish_eq _ (tags_full (standard n)) _

def check (v : State (Perm (Point (Fin n)))) (g : Perm (Point (Fin n))) :=
  Sims.Cache.accepts (tagged n) v g

theorem check_iff (g : Perm (Point (Fin n))) :
    check (m.solve P Q a C) g = true ↔ m.Rel P Q g := by
  rw [solve_eq,check,Sims.Cache.accepts_iff]
  exact (((Records.matches_iff _ _).mp (m.exact_answer _ P Q a C)) g).symm

def Specification (v : State (Perm (Point (Fin n)))) :=
  (v = none ↔ ¬ ∃ σ, m.accepts σ ∧ ∃ p, Valid P Q σ p) ∧
  (∀ r L, v = some (r,L) → m.Rel P Q r ∧ groupOf L = m.aut P ∧
    (∀ f, m.Rel P Q f ↔ f ∈ coset r (groupOf L)) ∧
    L.length ≤ 3+(n.log2+1)*(n.log2+3)) ∧
  (∀ g, check v g = true ↔ m.Rel P Q g)

theorem correct : m.Specification P Q (m.solve P Q a C) := by
  refine ⟨?_,?_,m.check_iff P Q a C⟩
  · rw [solve_eq,decisions]
  intro r L e
  rw [solve_eq] at e
  obtain ⟨h,j,k,_⟩ := m.emits _ _ _ _ _ e
  exact ⟨h,j,k,by simpa only [Fintype.card_fin] using m.limit _ _ _ _ _ e⟩

end Mode

end QIso.Latin

