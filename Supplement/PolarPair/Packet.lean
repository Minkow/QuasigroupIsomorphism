import Supplement.PolarPair.Bundle
import Supplement.PolarPair.Span
import Supplement.FullDegree.Conclusion

/-!
# Five hyperbolic positions suffice

Reserve two positions for the linear part. The two short roots use
opposite ends of the same third pair as parameters. The other two
pairs carry both their pivots and the residual translations.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}

def site {r : ℕ} (m : r ≤ n) (k : Fin r) : Fin n := k.castLE m

theorem sites {r : ℕ} (m : r ≤ n) : Function.Injective (site m) :=
  fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)

theorem apart {r : ℕ} (m : r ≤ n) {a b : Fin r} (d : a ≠ b) : site m a ≠ site m b :=
  (sites m).ne d

theorem auxiliary [Finite V] [Finite K] (hi : 7 ≤ finrank K V)
    (s : Singular O x) (l : O.B x w = 0) :
    ∃ g ∈ Recognition.Derived O, ∃ t, Slide O x w t g ∧ (w = 0 → g = 1) := by
  by_cases k : w = 0
  · subst w
    exact ⟨1,Subgroup.one_mem _,0,(zero_long O x).slide,fun _ => rfl⟩
  obtain ⟨g,p,t,e⟩ := residual_slide hi s l
  exact ⟨g,p,t,e,fun h => (k h).elim⟩

structure Packet (C : Chart O n) (m : 5 ≤ n) where
  b : Fin 2 → C.W
  span : ∀ U : Submodule K V, (∀ i, tail C (b i) ∈ U) → ∀ u, tail C u ∈ U
  a : V ≃ₗ[K] V
  r : V ≃ₗ[K] V
  f : K
  e : K
  a_mem : a ∈ Recognition.Derived O
  r_mem : r ∈ Recognition.Derived O
  fst : Slide O (F C (site m 2)) (tail C (b 0)) f a
  snd : Slide O (E C (site m 4)) (tail C (b 1)) e r
  trivial_tail : FullDegree.Flat O → a = 1 ∧ r = 1
  neg : V ≃ₗ[K] V
  pos : V ≃ₗ[K] V
  central : V ≃ₗ[K] V
  d : K
  seed : Seed O d
  neg_mem : neg ∈ Recognition.Derived O
  pos_mem : pos ∈ Recognition.Derived O
  central_mem : central ∈ Recognition.Derived O
  minus : Short O (F C (site m 2)) (F C (site m 3)) neg
  plus : Short O (E C (site m 4)) (E C (site m 3)) pos
  long : Long O (E C (site m 4)) d central

theorem packet [Finite V] [Finite K] (m : 5 ≤ n)
    (few : finrank K C.W ≤ 2) (zero : FullDegree.Flat O → finrank K C.W = 0) :
    Nonempty (Packet C m) := by
  have room : 7 ≤ finrank K V := by have := C.rank; omega
  obtain ⟨b,k⟩ := padding C few
  obtain ⟨a,ma,t,g,c⟩ := auxiliary room (singF C (site m 2)) (F_tail C _ (b 0))
  obtain ⟨l,ml,z,j,u⟩ := auxiliary room (singE C (site m 4)) (E_tail C _ (b 1))
  have empty (h : FullDegree.Flat O) : a = 1 ∧ l = 1 := by
    letI : FiniteDimensional K C.W := Module.Finite.of_finite
    letI : Subsingleton C.W := finrank_zero_iff.mp (zero h)
    exact ⟨c (by rw [Subsingleton.elim (b 0) 0,map_zero]),
      u (by rw [Subsingleton.elim (b 1) 0,map_zero])⟩
  obtain ⟨r,p,v⟩ := short_derived room (singF C (site m 2)) (singF C (site m 3)) (FF _ _ _)
  obtain ⟨s,q,w⟩ := short_derived room (singE C (site m 4)) (singE C (site m 3)) (EE _ _ _)
  obtain ⟨d,y⟩ := seed O
  have ne := apart m (by decide : (4 : Fin 5) ≠ 1)
  obtain ⟨f,mem,x⟩ := long_derived room (singE C (site m 1)) (singE C (site m 4))
    (EE _ _ _) y.good (linear_iso C (by omega) (BlockTest.move K ne 1))
    (by rw [elementary_E,one_smul])
  exact ⟨⟨b,k,a,l,t,z,ma,ml,g,j,empty,r,s,f,d,y,p,q,mem,v,w,x⟩⟩

namespace Packet
variable {C} {m : 5 ≤ n} (B : Packet C m)

def matrix := B.a * B.neg * (B.r * B.central * B.pos)

theorem mem : B.matrix ∈ Recognition.Derived O := by
  let T := Recognition.Derived O
  exact T.mul_mem (T.mul_mem B.a_mem B.neg_mem)
    (T.mul_mem (T.mul_mem B.r_mem B.central_mem) B.pos_mem)

theorem iso : B.matrix ∈ fullGroup O := inside O B.mem

theorem eval (v : V) : B.matrix v = B.a (B.neg (B.r (B.central (B.pos v)))) := rfl

end Packet
end QIso.Supplement.PolarPair
