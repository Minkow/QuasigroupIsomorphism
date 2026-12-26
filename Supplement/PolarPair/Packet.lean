import Supplement.PolarPair.Nonzero
import Supplement.FullDegree.Conclusion

/-!
# Two perpendicular pivots after two reserved positions

If a fifth position is available, use its opposite endpoints in
the two translation parameters. Otherwise the anisotropic part
forces both pivot coefficients to be nonzero.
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

structure Packet (C : Chart O n) (m : 4 ≤ n) where
  b : Fin 2 → C.W
  span : ∀ U : Submodule K V, (∀ i, tail C (b i) ∈ U) → ∀ u, tail C u ∈ U
  u : V
  v : V
  a : V ≃ₗ[K] V
  r : V ≃ₗ[K] V
  f : K
  e : K
  d : K
  seed : Seed O d
  a_mem : a ∈ Recognition.Derived O
  r_mem : r ∈ Recognition.Derived O
  fst : Slide O (F C (site m 2)) (tail C (b 0) + u) f a
  snd : Slide O (E C (site m 3)) (tail C (b 1) + v) e r
  branch : (∃ i : Fin n, 4 ≤ i.val ∧ u = F C i ∧ v = E C i) ∨
    (u = 0 ∧ v = 0 ∧ f ≠ 0 ∧ e ≠ 0)
  flat : FullDegree.Flat O → b 0 = 0 ∧ b 1 = 0 ∧ f = 0 ∧ e = d

theorem packet [Finite V] [Finite K] (m : 4 ≤ n) (hi : 9 ≤ finrank K V)
    (few : finrank K C.W ≤ 2) (ani : Anisotropic C) : Nonempty (Packet C m) := by
  have room : 7 ≤ finrank K V := by omega
  obtain ⟨b,k,nz⟩ := two_parameters C few
  obtain ⟨d,y⟩ := seed O
  have p := singF C (site m 2)
  have q := singE C (site m 3)
  by_cases w : 4 < n
  · let j : Fin n := ⟨4,w⟩
    have i : 4 ≤ j.val := le_rfl
    have o : O.B (F C (site m 2)) (tail C (b 0) + F C j) = 0 := by
      rw [O.B.add,F_tail,FF,add_zero]
    have l : O.B (E C (site m 3)) (tail C (b 1) + E C j) = 0 := by
      rw [O.B.add,E_tail,EE,add_zero]
    by_cases z : FullDegree.Flat O
    · letI : FiniteDimensional K C.W := Module.Finite.of_finite
      letI : Subsingleton C.W := finrank_zero_iff.mp (ani.empty z)
      have s (i : Fin 2) : b i = 0 := Subsingleton.elim _ _
      obtain ⟨g,mg,hg⟩ := short_derived room p (singF C j) (FF _ _ _)
      obtain ⟨r,mr,hr⟩ := short_derived room q (singE C j) (EE _ _ _)
      have ne := apart m (by decide : (3 : Fin 4) ≠ 1)
      obtain ⟨f,mf,hf⟩ := long_derived room (singE C (site m 1)) q (EE _ _ _) y.good
        (linear_iso C (BlockTest.move K ne 1)) (by rw [elementary_E,one_smul])
      refine ⟨⟨b,k,_,_,g,f*r,0,d,d,y,mg,(Recognition.Derived O).mul_mem mf mr,?_,?_,
        Or.inl ⟨j,i,rfl,rfl⟩,fun _ => ⟨s _,s _,rfl,rfl⟩⟩⟩
      · rw [s,map_zero,zero_add]
        exact hg.slide
      have u := hf.slide.mul hr.slide q (O.B.zero_right _) (EE C _ _)
      rw [s,map_zero]
      rwa [O.B.zero_left,mul_zero,add_zero,add_zero] at u
    obtain ⟨g,mg,t,hg⟩ := residual_slide room p o
    obtain ⟨r,mr,e,hr⟩ := residual_slide room q l
    exact ⟨⟨b,k,_,_,g,r,t,e,d,y,mg,mr,hg,hr,Or.inl ⟨j,i,rfl,rfl⟩,fun h => (z h).elim⟩⟩
  have t : 0 < finrank K C.W := by have := C.rank; omega
  obtain ⟨g,mg,f,hg⟩ := residual_slide room p (F_tail C _ (b 0))
  obtain ⟨r,mr,e,hr⟩ := residual_slide room q (E_tail C _ (b 1))
  have f0 := tail_coefficient ani (nz t 0) (singE C (site m 2))
    (by rw [FE,if_pos rfl]; exact one_ne_zero) (E_tail C _ _) hg mg
  have e0 := tail_coefficient ani (nz t 1) (singF C (site m 3))
    (by rw [EF,if_pos rfl]; exact neg_ne_zero.mpr (eta_ne O)) (F_tail C _ _) hr mr
  exact ⟨⟨b,k,0,0,g,r,f,e,d,y,mg,mr,by rwa [add_zero],by rwa [add_zero],
    Or.inr ⟨rfl,rfl,f0,e0⟩,fun h => (t.ne' (ani.empty h)).elim⟩⟩

namespace Packet
variable {C} {m : 4 ≤ n} (B : Packet C m)

def matrix := B.a * B.r

theorem mem : B.matrix ∈ Recognition.Derived O :=
  (Recognition.Derived O).mul_mem B.a_mem B.r_mem

theorem iso : B.matrix ∈ fullGroup O := inside O B.mem

theorem eval (v : V) : B.matrix v = B.a (B.r v) := rfl

end Packet
end QIso.Supplement.PolarPair
