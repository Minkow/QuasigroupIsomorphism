import Quasigroup.FibrePinSolve

/-! The index test uses at most as many positions as there are coordinates. A successful comparison determines an entire coset and hence a subgroup preserving the chosen kernel. -/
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
open Family FibreArchive FibrePass FibreRead FibreScale FibreMeter KnownBoard PrimeCuts Clifford
variable {α β δ O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C F : Call V 3 (fun _ => (k:ℝ)*m) O} {i j : V.Names}
    {Q : Table β} {w : Follow.Ink δ} {u : α → δ} {v : β → δ} {e : α ≃ β}
    (U : Origin F Q w u v e n k) (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    (q : FibreArchive.Path F C n k)
variable (g : C.proj.range) (L : List C.proj.range) (x y : V.Names)

def perm := action C.D A.A.aux A.A.detects C.moves (A.A.sectionMap t)
def position (x : V.Names) := slot C.D A.A.aux x

omit [Finite O] in
theorem test (h : C.H) :
    perm t A (C.proj.rangeRestrict h) (position A x) = position A y ↔ Route C.D h x y :=
  turn_iff C.D A.A.aux x A.A.detects C.moves (A.A.sectionMap t) h y

omit [Finite O] in
theorem edge (h : C.proj.range) :
    (seen (C := C) .unary).edge x y h ↔
      perm t A h (position A x) = position A y ∧ Cut.common C x h := by
  change (∃ z, C.proj z = h.val ∧ Route C.D z x y ∧ At C.D C.B x z) ↔ _
  constructor
  · rintro ⟨z,e,v,u⟩
    have p : C.proj.rangeRestrict z = h := Subtype.ext e
    exact ⟨p ▸ (test t A x y z).mpr v,z,p,u⟩
  rintro ⟨e,z,rfl,h⟩
  exact ⟨z,rfl,(test t A x y z).mp e,h⟩

def gate :=
  FibreRead.select (perm t A) (position A x) (position A y)
    (p.access (p.group size room A))
    ((bound C.D A.A.aux).trans
      ((V.index_count.trans size).trans ((expands p.w.toReady).trans
        ((binary p.w.lifted.core.big).trans (Nat.pow_le_pow_right (by decide)
          (Nat.le_mul_of_pos_left _ (by unfold NameBoard.width; omega))))))) g L

def cut (z : C.proj.range) (S : List C.proj.range)
    (h : ∀ r, r ∈ coset z (groupOf S) → perm t A r (position A x) = position A y) :
    Cut C x where
  r := (A.A.sectionMap t).lift z.val z.property
  keys := S
  stable u m := (test t A x x u).mp (FibreRead.fixed _ _ _ h _ m)

omit [Finite O] in
theorem front (z : C.proj.range) (S : List C.proj.range)
    (h : ∀ r, r ∈ coset z (groupOf S) → perm t A r (position A x) = position A y) :
    (cut t A x y z S h).front = z := Subtype.ext ((A.A.sectionMap t).right z.val z.property)

end QIso.FibrePin

