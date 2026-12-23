import Quasigroup.FibreReadSlice

/-! The effective group sees only the current base and the point action on one row. Map the given generators to this image. The left translate is used once in the cross-table identification. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open Active FibreArchive
variable {Q : Table β} {w : Follow.Ink δ} {i : α → δ} {j : β → δ} {e : α ≃ β}
    (U : Origin D Q w i j e n k) {R : Rows D G} {J : V.Strip a}
namespace Slice
variable (s : Slice R J)

def pair : s.domain →* G × Perm ↥(V.row J.val) :=
  (R.B.proj.comp s.domain.subtype).prod (s.step U)

abbrev Joint := (s.pair U).range

def project : s.Joint U →* G := (MonoidHom.fst _ _).comp (s.Joint U).subtype
def action : s.Joint U →* Perm ↥(V.row J.val) :=
  (MonoidHom.snd _ _).comp (s.Joint U).subtype

def into := (s.pair U).rangeRestrict
def list := s.seeds.map (s.into U)

theorem all : groupOf (s.list U) = ⊤ := by
  rw [list,Sims.project,s.generates]
  exact Subgroup.map_top_of_surjective _ (s.pair U).rangeRestrict_surjective

theorem right (x : s.domain) : s.project U (s.into U x) = R.B.proj x.val := rfl

theorem value (x : s.domain) (p : ↥(V.row J.val)) :
    (s.action U (s.into U x) p).val = U.W.perm (s.lift x) p.val := rfl

def wants := Reads P Q w i j (V.row J.val) (s.action U) (s.tail U)

theorem agrees (x : s.domain) :
    s.wants U (s.into U x) ↔ D.B.ok (s.front * s.lift x) J := by
  rw [U.result,map_mul]
  change _ ↔ Test P Q (source w i) (target w j)
    ((U.W.perm (s.lift x)).trans (s.tail U)) (V.row J.val)
  rw [Test,Test.image,s.stable U]
  unfold wants Reads
  refine exists_congr fun f => and_congr_right fun _ => and_congr_left' ?_
  exact ⟨fun h p hp => (h ⟨p,hp⟩).symm,fun h p => (h p.property).symm⟩

end Slice

end QIso.FibreRead

