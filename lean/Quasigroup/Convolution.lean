import Quasigroup.Compare

/-! The additive monoid of independent convolutions on a finite group.
Here n • P is a sum of n independent copies. The pushforward of one
sample under x ↦ n • x is called P.scale n. They need not agree. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy
open Law

structure Prob (G : Type*) [Fintype G] where
  p : G → ℝ
  valid : p ∈ stdSimplex ℝ G

namespace Prob
variable {G Ω Δ Λ : Type*} [Fintype G] [Fintype Ω] [Fintype Δ] [Fintype Λ]

def ofVar (μ : Law Ω) (X : Ω → G) : Prob G :=
  ⟨μ.dist X,μ.dist_nonneg X,μ.dist_sum X⟩

@[ext] theorem ext {P Q : Prob G} (h : P.p = Q.p) : P = Q := by cases P; cases Q; congr

def draw (P : Prob G) := realize P.valid
def val (P : Prob G) : Occupied P.p → G := Subtype.val

@[simp] theorem realize_of (P : Prob G) : ofVar P.draw P.val = P := ext (realized _)

theorem of_eq {μ : Law Ω} {ν : Law Δ} {X : Ω → G} {Y : Δ → G} :
    ofVar μ X = ofVar ν Y ↔ μ.Same ν X Y :=
  ⟨fun h => same_of_dist (congrArg Prob.p h),fun h => ext h.dist⟩

def entropy (P : Prob G) := shannon P.p

@[simp] theorem ent_of (μ : Law Ω) (X : Ω → G) : (ofVar μ X).entropy = μ.ent X :=
  (μ.distribution_entropy X).symm

theorem draw_ent (P : Prob G) : P.draw.ent P.val = P.entropy := by rw [← ent_of,realize_of]

def map {H : Type*} [Fintype H] (P : Prob G) (f : G → H) :=
  ofVar P.draw (fun i => f (P.val i))

theorem map_of {H : Type*} [Fintype H] (μ : Law Ω) (X : Ω → G) (f : G → H) :
    (ofVar μ X).map f = ofVar μ (fun i => f (X i)) :=
  of_eq.mpr ((of_eq.mp (realize_of (ofVar μ X))).map f)

variable [AddCommGroup G]

instance : Add (Prob G) where
  add P Q := ofVar (P.draw.prod Q.draw) (plus P.val Q.val)

instance : Zero (Prob G) where
  zero := ofVar (show Law Unit from ⟨fun _ => 1,fun _ => zero_lt_one,by simp⟩) (fun _ => 0)

theorem add_of (μ : Law Ω) (ν : Law Δ) (X : Ω → G) (Y : Δ → G) :
    ofVar μ X + ofVar ν Y = ofVar (μ.prod ν) (plus X Y) :=
  of_eq.mpr ((of_eq.mp (realize_of (ofVar μ X))).plus (of_eq.mp (realize_of (ofVar ν Y))))

theorem zero_of (μ : Law Ω) : ofVar μ (fun _ => (0 : G)) = 0 := by
  apply of_eq.mpr
  intro f
  rw [avg_const,avg_const]

theorem sum_commute (P Q : Prob G) : P + Q = Q + P := by
  apply of_eq.mpr
  intro f
  simp only [Law.avg, Fintype.sum_prod_type,Law.prod,plus]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [add_comm,mul_comm (P.draw.p _)]

theorem sum_assoc (P Q R : Prob G) : P + Q + R = P + (Q + R) := by
  conv_lhs => rhs; rw [← realize_of R]
  conv_rhs => lhs; rw [← realize_of P]
  change ofVar (P.draw.prod Q.draw) (plus P.val Q.val) + ofVar R.draw R.val =
    ofVar P.draw P.val + ofVar (Q.draw.prod R.draw) (plus Q.val R.val)
  rw [add_of,add_of]
  apply of_eq.mpr
  intro f
  simp only [avg_prod,plus,add_assoc]

theorem sum_zero (P : Prob G) : P + 0 = P := by
  rw [← zero_of (G := G) P.draw]
  conv_lhs => lhs; rw [← realize_of P]
  rw [add_of]
  conv_rhs => rw [← realize_of P]
  exact of_eq.mpr fun f => by simpa [plus] using P.draw.left_avg P.draw (f ∘ P.val)

instance : AddCommMonoid (Prob G) where
  add_assoc := sum_assoc
  add_comm := sum_commute
  zero_add p := (sum_commute _ _).trans (sum_zero p)
  add_zero := sum_zero
  nsmul := nsmulRec

def reflect (P : Prob G) := P.map Neg.neg
def scale (P : Prob G) (n : ℕ) := P.map fun x => n • x

theorem reflect_of (μ : Law Ω) (X : Ω → G) :
    (ofVar μ X).reflect = ofVar μ (-X) := map_of _ _ _

theorem scale_of (μ : Law Ω) (X : Ω → G) (n : ℕ) :
    (ofVar μ X).scale n = ofVar μ (fun i => n • X i) := map_of _ _ _

theorem reflect_twice (P : Prob G) : P.reflect.reflect = P := by
  rw [← realize_of P,reflect_of,reflect_of,neg_neg]

theorem reflect_entropy (P : Prob G) : P.reflect.entropy = P.entropy := by
  rw [← realize_of P,reflect_of,ent_of,ent_of,neg]

theorem reflect_add (P Q : Prob G) : (P+Q).reflect = P.reflect + Q.reflect := by
  rw [← realize_of P,← realize_of Q,add_of,reflect_of,reflect_of,reflect_of,add_of]
  congr 1
  funext x
  simp [plus,add_comm]

theorem scale_add (P Q : Prob G) (n : ℕ) :
    (P+Q).scale n = P.scale n + Q.scale n := by
  rw [← realize_of P,← realize_of Q,add_of,scale_of,scale_of,scale_of,add_of]
  congr 1
  funext x
  simp [plus,smul_add]

theorem scale_mul (P : Prob G) (a b : ℕ) : P.scale (a*b) = (P.scale b).scale a := by
  rw [← realize_of P,scale_of,scale_of,scale_of]
  simp [mul_smul]

@[simp] theorem scale_one (P : Prob G) : P.scale 1 = P := by
  rw [← realize_of P,scale_of]
  simp

theorem noise (P Q : Prob G) : P.entropy ≤ (P+Q).entropy := by
  rw [← realize_of P,← realize_of Q,add_of,ent_of,ent_of]
  exact Law.noise _ _ _ _

theorem add_neg (μ : Law Ω) (ν : Law Δ) (X : Ω → G) (Y : Δ → G) :
    ofVar μ X + (ofVar ν Y).reflect = ofVar (μ.prod ν) (minus X Y) := by
  rw [reflect_of,add_of]
  congr 1
  funext w
  simp [plus,minus,sub_eq_add_neg]

def distance (P Q : Prob G) := (P+Q.reflect).entropy - (P.entropy+Q.entropy)/2
def gap (P Q : Prob G) := (P+Q).entropy - (P.entropy+Q.entropy)/2

theorem distance_of (μ : Law Ω) (ν : Law Δ) (X : Ω → G) (Y : Δ → G) :
    (ofVar μ X).distance (ofVar ν Y) = μ.dR ν X Y := by
  rw [distance, add_neg, ent_of, ent_of, ent_of]
  rfl

theorem gap_of (μ : Law Ω) (ν : Law Δ) (X : Ω → G) (Y : Δ → G) :
    (ofVar μ X).gap (ofVar ν Y) = μ.dPlus ν X Y := by
  rw [gap, add_of, ent_of, ent_of, ent_of]
  rfl

theorem triangle (P Q R : Prob G) : P.distance Q ≤ P.distance R + R.distance Q := by
  rw [← realize_of P,← realize_of Q,← realize_of R,distance_of,distance_of,distance_of]
  exact triangle_indep _ _ _ _ _ _

theorem self_le (P Q : Prob G) : P.distance P ≤ 2*P.gap Q := by
  rw [← realize_of P,← realize_of Q,distance_of,gap_of]
  exact self_bound _ _ _ _

end Prob
end QIso.Entropy
