import Quasigroup.ScalarOrbitCapacity

/-! One cyclic-coordinate refinement with a concrete Boolean test. The query never constructs characters, enumerates additive maps or solves a cocycle in a larger ambient group. -/
set_option autoImplicit false
namespace QIso.ScalarOrbit
open Short Glue Schreier Flatten
universe u v w a b i j
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] {n : ℕ}
variable (q r : Scalar X n)
variable [NeZero n] [Fintype X]

def fits (q r : Scalar X n) (g : G) :=
  decide (∀ x, q.value x = r.value (g • x))

def query (G : Type u) [Group G] [DistribMulAction G X] : Query G :=
  ⟨fits q q,fits q r,Fintype.card X⟩

theorem link (G : Type u) [Group G] [DistribMulAction G X] :
    Link (base q r G) (exact q r G) (query q r G) where
  subset := weaker q r
  smaller := fun g h => weaker q q g h
  hom _ := decide_eq_true_iff
  target _ := decide_eq_true_iff
  capacity := capacity q r G

variable {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (a : State G) (inside : ∀ g, (reply a).denotes g → (base q r G).accepts g)
include ok inside in
theorem restrict (g : G) :
    (reply (step member (query q r G) a)).denotes g ↔
      (reply a).denotes g ∧ (exact q r G).accepts g :=
  (link q r G).restricted ok a inside g

theorem size {x : G} {S : List G}
    (inRange : ∀ g, (reply (some (x,S))).denotes g → (base q r G).accepts g) :
    let T := tour (fits q q) S (Fintype.card X)
    T.length ≤ Fintype.card X ∧
      (raw (fits q q) S T).length ≤ 2*S.length*Fintype.card X := by
  have w := link q r G
  have m := inRange x (mem_coset.mpr ⟨1,Subgroup.one_mem _,mul_one _⟩)
  have l : groupOf S ≤ (base q r G).source := by
    intro g u
    have v := ((base q r G).cosets x m (x*g)).mp (inRange _ (mem_coset.mpr ⟨_,u,rfl⟩))
    rwa [inv_mul_cancel_left] at v
  have b : Small (groupOf S) (exact q r G).source (Fintype.card X) :=
    fun T sub => w.capacity T (fun t h => l (sub t h))
  have f := (closed w.hom b).1
  have t := b _ f.inside f.unique
  exact ⟨t,(raw_count _ _ _).le.trans (Nat.mul_le_mul_left _ t)⟩

end QIso.ScalarOrbit

