import Supplement.PolarPair.SignTransport
import Supplement.PolarPair.Witness
import Supplement.PolarIndex.Plane

/-!
# Two generators in dimension at least eleven

A signed cycle transports a rotation to a neighboring pair. The
overlapping rotations generate the linear subgroup. In the exceptional
case the cycle transports sign changes instead. Removing the linear
part leaves the same packet in either case.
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
open Trim
variable {n : ℕ} {C : Chart O n} {i j : Fin n}
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

variable {m : 5 ≤ n}

theorem start (H : Subgroup (V ≃ₗ[K] V)) (C : Chart O n)
    (t : H.comap (linear C) = ⊤) : ContainsLinear C H := by
  intro g
  change g ∈ H.comap (linear C)
  rw [t]
  trivial

theorem pair_chart [Finite K] [Finite V] [IsSimpleGroup (Projectivization (fullGroup O))]
    (C : Chart O n) (m : 5 ≤ n) (few : finrank K C.W ≤ 2)
    (zero : FullDegree.Flat O → finrank K C.W = 0) :
    ∃ a b : Projectivization (fullGroup O), Subgroup.closure {a,b} = ⊤ := by
  letI := Fintype.ofFinite K
  have room : 5 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨B⟩ := packet C m few zero
  obtain ⟨u,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  have ik : site m 0 ≠ site m 2 := apart m (by decide)
  obtain ⟨A,f,w,e⟩ := Rotation.align K room (finRotate n) (first_edge m) ik (apart m (by decide))
  have a := linear_mem C (by omega) A
  have c := cyclic (by omega : 2 ≤ n)
  have t : finRotate n (site m 0) = site m 1 := successor m (by decide)
  by_cases sq : (u : K)^2 = 4
  · apply B.criterion a (B.second_mem room)
    intro H h y
    obtain ⟨d,x⟩ := B.separate room y
    have root := B.elementary room w h d x
    have l : ContainsLinear C H := by
      apply start H C
      apply SL.finish c (away m) w h (site m 0)
      have root_at (j : Fin n) (hj : site m 0 ≠ j) (z : j = site m 1) :
          ∀ b : K, BlockTest.move K hj b ∈ H.comap (linear C) := by
        subst j
        exact Rotation.twice (first_edge m) gen sq root
      exact root_at _ _ t
    exact ⟨l,(H.mul_mem_cancel_left (l (BlockTest.move K (first_edge m) 1))).mp x⟩
  apply B.criterion a ((Recognition.Derived O).mul_mem
    (linear_mem C (by omega) (Rotation.rot (first_edge m).symm (u : K))) B.mem)
  intro H h y
  obtain ⟨r,b⟩ := B.regular u sq y
  exact ⟨start H C (Rotation.cycle c (away m) w h t (successor m (by decide))
    ik e gen sq (first_edge m) r),b⟩

theorem pair [Finite K] [Finite V] [IsSimpleGroup (Projectivization (fullGroup O))]
    (hi : 11 ≤ finrank K V) :
    ∃ a b : Projectivization (fullGroup O), Subgroup.closure {a,b} = ⊤ := by
  by_cases h : FullDegree.Flat O
  · obtain ⟨n,d,⟨C⟩⟩ := FullDegree.split h
    have r := C.rank
    exact pair_chart C (by omega) (by omega) (fun _ => by omega)
  let n := (finrank K V-1)/2
  obtain ⟨C⟩ := PolarIndex.chart O n (by unfold n; omega)
  have few : finrank K C.W ≤ 2 := by have := C.rank; unfold n at *; omega
  exact pair_chart C (by unfold n; omega) few (fun k => (h k).elim)

end QIso.Supplement.PolarPair
