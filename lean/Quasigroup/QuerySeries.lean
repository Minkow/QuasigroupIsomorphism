import Quasigroup.RestrictedPlan
import Quasigroup.AffineProgram

/-! Concatenating test lists implements conjunction on the
current coset. Every list can be compiled independently. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short Glue
universe u v
variable {G : Type u} [Group G] {A B : Goal G} {q : Query G}
  {P : List (Query G)} {member : G → List G → Bool}
  (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

structure Filter (p : G → Prop) where
  tests : List (Query G)
  works : ∀ {member : G → List G → Bool}, (∀ g S, member g S = true ↔ g ∈ groupOf S) →
    ∀ (s : State G) (g : G),
      (reply (run member s tests)).denotes g ↔ (reply s).denotes g ∧ p g

namespace Filter
variable {K : Type v} {p : K → G → Prop} (f : ∀ k, Filter (p k))

def series (L : List K) := L.flatMap fun k => (f k).tests

omit [Group G] in
theorem lengths_aux {X : Type u} (L : List K) (F : K → List X) :
    (L.flatMap F).length = (L.map (fun k => (F k).length)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [ih]

theorem lengths (L : List K) :
    (series f L).length = (L.map fun k => (f k).tests.length).sum :=
  lengths_aux _ _

include ok in
theorem together (s : State G) (L : List K) (g : G) :
    (reply (run member s (series f L))).denotes g ↔
      (reply s).denotes g ∧ ∀ k ∈ L, p k g := by
  induction L generalizing s with
  | nil => simp [series,run]
  | cons k L ih =>
    have e : series f (k::L) = (f k).tests ++ series f L := List.flatMap_cons
    rw [e,show run member s ((f k).tests ++ series f L) =
      run member (run member s (f k).tests) (series f L) from List.foldl_append,
      ih,(f k).works ok,List.forall_mem_cons,and_assoc]

def compile (L : List K) (full : ∀ k, k ∈ L) : Filter (fun g => ∀ k, p k g) where
  tests := series f L
  works := fun h s g => (together h f s L g).trans (and_congr_right fun _ =>
    ⟨fun a k => a k (full k),fun a k _ => a k⟩)

variable {r : G → Prop}

def adapt (t : Filter r) {q : G → Prop} (e : ∀ g, q g ↔ r g) : Filter q where
  tests := t.tests
  works := fun h s g => (t.works h s g).trans (and_congr_right fun _ => (e g).symm)

include ok in
theorem answer (t : Filter r) {S : List G} (gen : groupOf S = ⊤) :
    (reply (run member (start S) t.tests)).Correct r := by
  intro g
  refine Iff.trans ?_ (t.works ok (start S) g).symm
  exact ⟨fun m => ⟨show (1:G)⁻¹*g ∈ groupOf S from gen.symm ▸ Subgroup.mem_top _,m⟩,And.right⟩

end Filter
end QIso.Schreier

namespace QIso.Gluing.Patch
open Schreier
universe u v
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
    {P : Patch G M} {w : M} {n b : ℕ}

def Program.filter (p : P.Program w n b) : Schreier.Filter (fun g => P.error g = w) where
  tests := p.queries
  works := fun ok s g => by
    have h := p.route.restricted ok s (fun _ _ => AddSubgroup.mem_top _) g
    exact h.trans (and_congr_right (fun _ => P.target w g))

end QIso.Gluing.Patch
