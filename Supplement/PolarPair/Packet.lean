import Supplement.PolarPair.Four

/-!
# Four kinds of factors in one isometry

The ten positions numbered 4 through 13 contain the negative and
positive short roots, one long root, and up to four residual parameters.
The first four positions are reserved for extraction of the linear part.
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

def site (m : 16 ≤ n) (k : Fin 16) : Fin n := k.castLE m

theorem sites (m : 16 ≤ n) : Function.Injective (site m) :=
  fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)

theorem apart (m : 16 ≤ n) {a b : Fin 16} (d : a ≠ b) : site m a ≠ site m b :=
  (sites m).ne d

def last (m : 16 ≤ n) (i : Fin 4) : Fin n := ⟨10+i.val,by omega⟩

theorem last_inj (m : 16 ≤ n) : Function.Injective (last m) := by
  intro i j e
  exact Fin.ext (Nat.add_left_cancel (show 10+i.val = 10+j.val from congrArg Fin.val e))

theorem before (m : 16 ≤ n) {k : Fin 16} (d : k.val < 10) (i : Fin 4) :
    last m i ≠ site m k := fun e => (by omega : 10+i.val ≠ k.val) (congrArg Fin.val e)

structure Packet (C : Chart O n) (m : 16 ≤ n) where
  b : Fin 4 → C.W
  span : ∀ U : Submodule K V, (∀ i, tail C (b i) ∈ U) → ∀ u, tail C u ∈ U
  a : Fin 4 → V ≃ₗ[K] V
  coeff : Fin 4 → K
  terms : ∀ i, a i ∈ Recognition.Derived O ∧
    Slide O (E C (last m i)) (tail C (b i)) (coeff i) (a i)
  neg : V ≃ₗ[K] V
  pos : V ≃ₗ[K] V
  central : V ≃ₗ[K] V
  d : K
  seed : Seed O d
  neg_mem : neg ∈ Recognition.Derived O
  pos_mem : pos ∈ Recognition.Derived O
  central_mem : central ∈ Recognition.Derived O
  minus : Short O (F C (site m 4)) (F C (site m 5)) neg
  plus : Short O (E C (site m 8)) (E C (site m 9)) pos
  long : Long O (E C (site m 8)) d central

theorem packet [Finite V] [Finite K] (hi : 35 < finrank K V) (m : 16 ≤ n)
    (few : finrank K C.W ≤ 4) : Nonempty (Packet C m) := by
  obtain ⟨b,k⟩ := padding C few
  obtain ⟨a,c,l⟩ := choose_slides C hi (by omega) (last m) b
  obtain ⟨r,p,v⟩ := short_derived hi (singF C (site m 4)) (singF C (site m 5)) (FF _ _ _)
  obtain ⟨s,q,w⟩ := short_derived hi (singE C (site m 8)) (singE C (site m 9)) (EE _ _ _)
  obtain ⟨d,y⟩ := seed O
  have ne := apart m (by decide : (8 : Fin 16) ≠ 7)
  obtain ⟨f,u,x⟩ := long_derived hi (singE C (site m 7)) (singE C (site m 8))
    (EE _ _ _) y.good (linear_iso C (by omega) (BlockTest.move K ne 1))
    (by rw [elementary_E,one_smul])
  exact ⟨⟨b,k,a,c,l,r,s,f,d,y,p,q,u,v,w,x⟩⟩

namespace Packet
variable {C} {m : 16 ≤ n} (B : Packet C m)

def matrix := four B.a * B.neg * B.central * B.pos

theorem mem : B.matrix ∈ Recognition.Derived O := by
  let T := Recognition.Derived O
  exact T.mul_mem (T.mul_mem (T.mul_mem (four_mem (fun i => (B.terms i).1)) B.neg_mem)
    B.central_mem) B.pos_mem

theorem iso : B.matrix ∈ fullGroup O := inside O B.mem

theorem eval (v : V) : B.matrix v = four B.a (B.neg (B.central (B.pos v))) := rfl

theorem slides (i : Fin 4) :
    Slide O (E C (last m i)) (tail C (B.b i)) (B.coeff i) (B.a i) := (B.terms i).2

end Packet

end QIso.Supplement.PolarPair
