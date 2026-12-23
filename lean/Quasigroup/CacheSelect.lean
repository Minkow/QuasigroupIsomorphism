import Quasigroup.CacheTable
import Quasigroup.PartialTransport

/-! A refactoring theorem. The cached algorithm keeps exactly the same ordered sublist as recomputing the subgroup at every query. -/
set_option autoImplicit false
namespace QIso.Sims.Cache
open Short Schreier
universe u v w
variable {A : Type u} [Group A] {G : Type v} [Group G] {X : Type w}
  [MulAction G X] [DecidableEq X] (U : List X) (b : ℕ) (f : A →* G)
variable [Finite X] {U b f}
  (size : Nat.card X ≤ b) (base : Base (⊤ : Subgroup G) U) (faith : Function.Injective f)

omit [Finite X] in
include base faith in
theorem test {s : Record A G} (ok : Good U f s) (g : A) :
    (sift U s.2 (f g)).isNone = true ↔ g ∈ groupOf s.1 := by
  rw [Option.isNone_iff_eq_none,member_iff base ok.2.1,ok.1,project,Subgroup.mem_map]
  exact ⟨fun ⟨x,h,e⟩ => faith e ▸ h,fun h => ⟨_,h,rfl⟩⟩

variable {m : A → List A → Bool} (correct : ∀ x L, m x L = true ↔ x ∈ groupOf L)

include size base faith correct in
theorem exact_build (L : List A) : (build U b f L).1 = select m L := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [build,select,← ih]
    have e := Bool.eq_iff_iff.mpr ((test base faith (good size base L) g).trans
      (correct g _).symm)
    rw [add,e]
    split <;> rfl

def compact (U : List X) (b : ℕ) (f : A →* G) (s : State A) : State A :=
  s.map fun t => (t.1,(build U b f t.2).1)

include size base faith correct in
theorem compact_eq (s : State A) : compact U b f s = Soluble.shrink m s := by
  cases s
  · rfl
  simp only [compact,Soluble.shrink,Option.map_some,exact_build size base faith correct]

include size base in
theorem capacity (L : List A) : (build U b f L).2.length ≤ U.length*b :=
  ((good size base L).2.2).trans
    ((maximum _ _).trans (Nat.mul_le_mul_left _ size))

end QIso.Sims.Cache

