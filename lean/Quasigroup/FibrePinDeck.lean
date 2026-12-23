import Quasigroup.FibrePinKernel

/-! Build the orbit display by testing the old auxiliary labels against the subgroup generators. Repeated labels are eliminated before sifting. -/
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

def hit (y : A.aux.X) : Bool :=
  FibreAction.hit A.aux (s.lifted t A) (point (i := i) A) y

theorem hit_iff (y : A.aux.X) : s.hit t A y = true ↔ y ∈ s.zone A := by
  rw [hit,FibreAction.hit_iff A.aux s.part _ (s.lifts t A),FibreAction.eq]
  exact ⟨fun ⟨x,h,p⟩ => ⟨⟨x,h⟩,p⟩,fun ⟨x,p⟩ => ⟨_,x.property,p⟩⟩

def markInside (y : A.aux.X) : ↥(s.zone A) :=
  if h : s.hit t A y then ⟨y,(s.hit_iff t A y).mp h⟩ else ⟨_,s.center A⟩

theorem all : Function.Surjective (s.markInside t A) := fun y =>
  ⟨y.val,by rw [markInside,dif_pos ((s.hit_iff t A _).mpr y.property)]⟩

def labels : FlagScan.Deck ↥(s.zone A) :=
  letI := A.aux.labels.dec
  FibreAction.push A.aux.labels (s.markInside t A) (s.all t A)

def second : Board (s.Joint A) where
  X := ↥(s.zone A)
  labels := s.labels t A
  act := s.action A

def board : Board (s.Joint A) :=
  (A.base.pull C.proj.range.subtype).join (s.second t A) (s.project A)

theorem based : (s.board t A).Based := by
  intro y h
  obtain ⟨f,g⟩ := ((A.base.pull C.proj.range.subtype).fixes (s.second t A)
    (s.project A) y).mp h
  exact Subtype.ext (Prod.ext (Subtype.ext (A.based _ f)) g)

theorem degree : (s.board t A).degree ≤ A.full.degree := by
  rw [board,Board.degree_join,Display.degree]
  exact Nat.add_le_add_left (Nat.card_le_card_of_injective _ Subtype.val_injective) _

end Cut

end QIso.FibrePin

