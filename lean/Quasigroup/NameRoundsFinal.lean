import Quasigroup.NameRoundsLoop
import Quasigroup.NameRoundsCheck

/-! Read the terminal quotient of each side after the common number of rounds. The transport computed for it agrees with every possible name match for the same additive parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000

def finish (A : Profile P V) (h : j = Fintype.card α) : Index A j ≃ A.Names := by
  subst j
  exact Equiv.refl _

theorem finish_label (A : Profile P V) (h : j = Fintype.card α) (x : α) :
    finish A h (label A j x) = A.name x := by
  subst j
  rfl

theorem finish_back (A : Profile P V) (h : j = Fintype.card α) (x : α) :
    (finish A h).symm (A.name x) = label A j x :=
  (finish A h).symm_apply_eq.mpr (finish_label A h x).symm

variable [Add V] [Add W] (A : Profile P V) (B : Profile Q W) (t : V ≃+ W)

def link (x : AddAut V) (i : A.Names) (k : B.Names) :=
  ∃ d, Match A B d (cross t x) ∧ d i = k

abbrev Final (n : ℕ) := Track (compatible A B t) (link A B t) n

def promote (ha : j = Fintype.card α) (hb : j = Fintype.card β) :
    Prefix A B t j n → Final A B t n
  | .dead h => .dead h
  | .live b u => .live b {
    way := u.way.change (finish A ha).symm (finish B hb)
    short := u.short
    stays := u.stays
    carries := by
      rintro g p v i k ⟨d,m,e⟩
      obtain ⟨x,rfl⟩ := Quotient.mk_surjective i
      obtain ⟨y,rfl⟩ := Quotient.mk_surjective k
      change finish B hb (u.way.map g p ((finish A ha).symm (A.name x))) = B.name y
      rw [finish_back,u.carries g p v _ _ ⟨d,m,x,y,e,rfl,rfl⟩,finish_label] }

variable {b : Range (AddAut V)} (r : Pass (compatible A B t) (link A B t) n b)

theorem determined {x : AddAut V} {d : A.Names ≃ B.Names}
    (m : Match A B d (cross t x)) (p : b.has x) : r.way.map x p = d :=
  Equiv.ext (fun i => r.carries x p ⟨d,m⟩ i _ ⟨d,m,rfl⟩)

def board : b.Way (Board A.Names V) (Board B.Names W) where
  map x p := comparison (r.way.map x p) (cross t x).toEquiv
  triple p q s v e x := by
    let u := vectors t b
    exact ((r.way.prod (r.way.prod r.way)).sum ((r.way.prod u).sum (u.prod u))).triple p q s v e x

theorem iff_color [Nonempty V] (x : AddAut V) :
    (board A B t r).Good (fun e => ∀ z, color A z = color B (e z)) x ↔
      compatible A B t x := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨r.way.map x p,checked.mp h⟩
  rintro ⟨d,m⟩
  let p := r.stays x ⟨d,m⟩
  refine ⟨p,?_⟩
  change ∀ z, color A z = color B (comparison (r.way.map x p) (cross t x).toEquiv z)
  rw [determined A B t r m p]
  exact checked.mpr m

end QIso.NameRounds

