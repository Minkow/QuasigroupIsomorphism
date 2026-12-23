import Quasigroup.FibreMeterAll

/-! Only elements in the actual image have lifts. Run the search inside that image, including every translated pivot. Project the answer to the supplied ambient group at the end. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeter
open Short Schreier Glue Records FibreLink
universe u
variable {G I J : Type u} [Group G]
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 370000
open Family FibreAction FibrePass
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
  {a n k : ℕ} {b : V.Names → ℝ} {C : Call V a b O} {X : Type u}
  {i : Mode} {l : Limits} {r : Rate} (t : Input C X n k) (A : Display C)

def restrict (R : FibreLink.Matrix G I J) (W : Subgroup G) : FibreLink.Matrix W I J where
  edge x y g := R.edge x y g.val
  merge h u w := R.merge h u w

variable (i : Mode)

def seen := restrict (graph C i) C.proj.range

def gens := t.keys.map C.proj.rangeRestrict

theorem full : groupOf (gens t) = ⊤ := by
  rw [gens,Sims.project,t.generate]
  exact Subgroup.map_top_of_surjective _ C.proj.rangeRestrict_surjective

theorem viewed : (A.base.pull C.proj.range.subtype).Based :=
  fun x h => Subtype.ext (A.based x.val h)

theorem sizes (e : l.Bounds C.G (Index V a i) (Index V a i)) :
    l.Bounds C.proj.range (Index V a i) (Index V a i) :=
  ⟨(Nat.card_le_card_of_injective _ C.proj.range.subtype_injective).trans e.order,
   e.left,e.right⟩

def project (q : Task (seen (C := C) i) l r) : Receipt C i l r := by
  let z := q.solve (A.base.pull C.proj.range.subtype) (viewed A) (gens t) (full t)
  let s := Sims.push C.proj.range.subtype z.state
  have h : (reply s).Correct (fun g => g ∈ C.proj.range ∧ (graph C i).covers g) :=
    Sims.push_subtype z.state (graph C i).covers z.correct
  refine ⟨⟨reduce A.base s,?_,small _ A.based _⟩,z.spent,z.paid⟩
  intro g
  refine Iff.trans ?_ ((h g).trans (Soluble.shrink_eq (member_iff A.base A.based) _ _).symm)
  dsimp only
  rw [reads]
  exact ⟨fun y => ⟨by obtain ⟨x,_,e⟩ := y; exact ⟨x,e⟩,y⟩,And.right⟩

end QIso.FibreMeter

