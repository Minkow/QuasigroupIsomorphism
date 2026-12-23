import Quasigroup.FlagPlan

/-! One bounded orbit search per layer, in reverse order of the
increasing flag. The group need only be supplied by generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Schreier Short Glue
universe u v w
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]

namespace Patch
variable (P : Patch G M) (w : M) {n b : ℕ}

structure Program (P : Patch G M) (w : M) (n b : ℕ) where
  queries : List (Query G)
  route : Plan (P.congruence first w) (P.congruence last w) queries
  length : queries.length = n
  bound : ∀ q ∈ queries, q.bound = b

def program (s : Stages G b (⊥ : AddSubgroup M) ⊤ n) : P.Program w n b :=
  let L := P.compile w s last first
  ⟨L.choose,L.choose_spec.1,L.choose_spec.2.1,L.choose_spec.2.2⟩

namespace Program
variable {P w} (D : P.Program w n b)
variable {member : G → List G → Bool}
    (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s) {S : List G} (gen : groupOf S = ⊤)

include ok gen in
theorem correct :
    (reply (run member (start (select member S)) D.queries)).Correct (fun x => P.error x = w) :=
  fun x => (P.target w x).symm.trans
    (D.route.answer ok ((Short.generates ok S).trans (gen.trans (P.launch w).symm))
      (AddSubgroup.mem_top (P.error 1 - w)) x)

def compute (member : G → List G → Bool)
    (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s) (S : List G) (gen : groupOf S = ⊤) :
    {r : Reply G // r.Correct (fun x => P.error x = w)} :=
  ⟨_,D.correct ok gen⟩

def solve [Finite G] (S : List G) (gen : groupOf S = ⊤) :
    {r : Reply G // r.Correct (fun x => P.error x = w)} :=
  D.compute (fun g t => decide (g ∈ groupOf t)) (fun _ _ => decide_eq_true_iff) S gen

end Program
end Patch
end QIso.Gluing
