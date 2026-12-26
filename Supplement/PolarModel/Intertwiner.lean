import Supplement.PolarModel.Column
import Supplement.Realization.Extension

/-!
# A nonzero additive intertwiner is injective

For a nonzero vector in the kernel choose a singular covector
detecting it. A spare hyperbolic plane then sends a nonzero multiple
of one of its axes into the kernel. Its other axis sends that vector
to any prescribed singular vector, with the scalar adjusted first.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting
open Moving (Quasi)
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {g h : G}
variable {P Q L M : Pair O}
variable {R : G →* Ops V} {r : Roots π p}
variable {v v' : V}
variable {F : W →+ V}

def Intertwines (r : Roots π p) (ρ : G →* AddAut V) (F : W →+ V) : Prop :=
  ∀ ⦃a b⦄, Arrow O a b → ∀ w, F (Recognition.step O a b w) = δ r (op ρ) a b (F w)

theorem intertwiner [Finite K] [Finite W] [Nontrivial V] (u : Parallel r (op ρ))
    (h : Detects r (op ρ)) : ∃ F : W →+ V, Intertwines r ρ F ∧ ∃ w, F w ≠ 0 := by
  obtain ⟨v,n⟩ := exists_ne (0 : V)
  obtain ⟨x,y,s,t,e⟩ := exists_entry h u n
  obtain ⟨F,k⟩ := Column.extend u t h v
  have a {z : W} (w : Singular O z) : F z = entry r (op ρ) z y v :=
    (k _).unique (Column.start u t v w) h
  refine ⟨F,?_,x,(a s).symm ▸ e⟩
  intro i j b w
  rw [Recognition.step,map_add,a (b.snd.scale _),a (b.fst.scale _),(k w) b]

namespace Intertwines
variable (f : Intertwines r ρ F)
include f

theorem singular (k : Arrow O a b) {s : Recognition.Derived O} (t : Short O a b s.val)
    (w : W) : F (s.val w) = ρ (r.T a b) (F w) := by
  rw [t,map_add,f k]
  change F w + (ρ (r.T a b) (F w) - F w) = _
  abel

theorem kernel (e : F w = 0) (k : Arrow O a b) (t : O.B b w = 0) :
    F (O.B a w • b) = 0 := by
  have z := f k w
  rwa [Recognition.step,t,mul_zero,zero_smul,add_zero,e,map_zero] at z

theorem kernel_all [Finite K] [Finite W] (e : F w = 0) (k : Singular O a) (t : O.B a w ≠ 0)
    (s : Singular O x) : F x = 0 := by
  obtain ⟨P,l,m,d,_⟩ := fresh r.high O [a,w,x] (by simp)
  have z := f.kernel e ((l.right k).scale (O.B a w)⁻¹) (by rw [O.B.scale_left,m.1,mul_zero])
  rw [smul_smul,mul_inv_cancel₀ t,one_smul] at z
  have y := f.kernel z (d.left s) (O.B.flip_zero d.1)
  rwa [P.vu,one_smul] at y

theorem inj [Finite K] [Finite W] (n : ∃ w, F w ≠ 0) : Function.Injective F := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w e
  apply Realization.separates_vectors (O := O) (by have := r.high; omega)
  intro a s
  by_contra t
  obtain ⟨z,m⟩ := n
  obtain ⟨x,y,b,c,d,i,rfl⟩ := Realization.polar_spans O (by have := r.high; omega) z
  apply m
  rw [map_sub,map_add,f.kernel_all e s.good t c,f.kernel_all e s.good t d,
    f.kernel_all e s.good t i,zero_add,sub_zero]

end Intertwines
end QIso.Supplement.PolarModel
