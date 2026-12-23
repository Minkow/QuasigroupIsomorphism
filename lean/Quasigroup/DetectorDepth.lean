import Quasigroup.DetectorBatch
import Quasigroup.WordSection

/-! An arbitrary ordered sequence of block tests gives a prime-field filtration of degree strictly below its length. Only the displayed ordered tests are used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000

variable {I : Type j} {J : Type t} {N : I → Space.{u,i} p H} {n : ℕ}

def vanish : List (Batch N J) → AddSubgroup V → Prop
  | [], E => E = ⊥
  | B :: t, E => ∀ j, vanish t (moved (B.a j) E)

theorem depth [Finite V] [Module (ZMod p) V] {L : List (Batch N J)}
    (order : L.Pairwise Batch.precedes) (r : ∀ B ∈ L, B.ready E) (stable : InvariantUnder H E)
    (z : vanish L E) : Strict N L.length E := by
  induction L generalizing E with
  | nil => exact fun h => False.elim (h z)
  | cons B L ih =>
    have e := List.pairwise_cons.mp order
    intro _
    rw [List.length_cons,Nat.add_sub_cancel]
    refine ⟨Nat.succ_pos _,B.reduce stable (r B (List.mem_cons_self ..)) ?_⟩
    intro j
    exact ih e.2 (fun C m => B.next (r C (List.mem_cons_of_mem _ m)) (e.1 C m) j)
      (moved_stable stable (B.mark j).commutes) (z j)

theorem consequence [Finite V] [Module (ZMod p) V] {L : List (Batch N J)}
    (order : L.Pairwise Batch.precedes) (r : ∀ B ∈ L, B.ready E) (stable : InvariantUnder H E)
    (z : vanish L E) : Bound N (L.length-1) E := by
  intro Y _ _ sy m
  letI := sy.1
  exact (depth order r stable z (nonzero m)).2 sy m

def tests (V : Type v) [AddCommGroup V] [DistribMulAction G V] (b : Fin 3 → Batch N J) :=
  ∀ a : Fin 3 → J, wordAct V (fun i => (b i).a (a i)) [0,1,2] = 0

theorem three [Finite V] [Module (ZMod p) V] (b : Fin 3 → Batch N J)
    (h : ∀ i j, i < j → (b j).precedes (b i)) (z : tests V b) :
    Bound N 2 (⊤ : AddSubgroup V) := by
  have ord : [b 2,b 1,b 0].Pairwise Batch.precedes := by
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,List.Pairwise.nil,
      forall_eq_or_imp,forall_eq,and_true]
    exact ⟨⟨h 1 2 (by decide),h 0 2 (by decide)⟩,h 0 1 (by decide),fun _ a => False.elim a⟩
  intro Y _ _ sy kY
  refine consequence (E := (⊤ : AddSubgroup V)) ord (fun _ _ _ _ _ _ => AddSubgroup.mem_top _)
    (fun _ _ _ => AddSubgroup.mem_top _) ?_ sy kY
  intro k j i
  apply eq_bot_iff.mpr
  rintro _ ⟨_,⟨_,⟨x,_,rfl⟩,rfl⟩,rfl⟩
  exact AddSubgroup.mem_bot.mpr (DFunLike.congr_fun (z ![i,j,k]) x)

end QIso.Detector

