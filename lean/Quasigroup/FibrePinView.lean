import Quasigroup.FibrePinDeck

/-! Reuse the subgroup display to sift lifts of the joint image. Compose its quotient with the original row cover. The projection of a lift determines the row permutation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
open Family FibreArchive FibrePass
variable {α O T : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C F : Call V a b O} {i j : V.Names}
namespace Cut
variable (t : Input C T n k) (A : Display C) (s : Cut C i)
variable (p : Source F C)

theorem faithful : (A.full.pull s.part.subtype).Based :=
  fun x h => Subtype.ext (A.faithful x.val h)

def up (g : s.Joint A) :=
  ((s.board t A).table (A.full.pull s.part.subtype) (s.into A) (s.seeds t A)).back g

theorem right (g : s.Joint A) : s.into A (s.up t A g) = g :=
  (s.board t A).returns _ _ _ (s.based t A) (s.faithful A) (s.spans t A) g
    ((s.pair A).rangeRestrict_surjective g)

def cover : FibreArchive.Cover F.H (s.Joint A) :=
  (p.B.below s.part).quotient (s.into A) (s.up t A) (s.right t A) s.extra (s.ker A)

theorem length : (s.cover t A p).keys.length ≤ block V n k + p.B.keys.length := by
  rw [cover,Cover.quotient_length,Cover.below_length]
  exact Nat.add_le_add_right (s.extra_size t) _

def old := (C.σ.comp C.proj.range.subtype).comp (s.project A)

def rows : Rows F (s.Joint A) where
  B := s.cover t A p
  r := p.shift s.r
  π := s.old A
  base x := p.base x.val
  down x y h := by
    change F.B.perm (p.B.incl x.val) = F.B.perm (p.B.incl y.val)
    rw [←p.perm,←p.perm]
    exact C.B.base (congrArg (fun z : s.Joint A => (s.project A z).val) h)

def list := (s.seeds t A).map (s.into A)

theorem generates : groupOf (s.list t A) = ⊤ := by
  rw [list,Sims.project,s.spans]
  exact Subgroup.map_top_of_surjective _ (s.pair A).rangeRestrict_surjective

end Cut

end QIso.FibrePin

