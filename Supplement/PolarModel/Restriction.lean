import Supplement.PolarModel.Coordinates
import Supplement.PolarModel.Order
import Supplement.PolarPair.Packet

/-!
# From the linear restriction to all lifted shears

Four distinct chart indices give a parallel pair and both dual
planes. A single noncentral shear normally generates the cover.
All its conjugates are among the chosen lifts.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup Commuting Moving
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
open Polar hiding step
open PolarPair Isometry Recognition
variable {K W : Type v} [Field K] [AddCommGroup W] [Module K W]
  {O : Model K W} {x y z w a b : W}
variable {π : G →* Projectivization (fullGroup O)} {g h : G}
  {s t : Recognition.Derived O}
variable {P Q L M : Pair O}
variable {R : G →* Ops V} {r : Roots π p}
open BlockTest
variable {n : ℕ} {C : Chart O n} {i j k l : Fin n} {m : 4 < n}
  {f : Matrix.SpecialLinearGroup (Fin n) K →* G}

def Generates (r : Roots π p) : Prop :=
  ∀ H : Subgroup G, (∀ ⦃x y⦄, Arrow O x y → r.T x y ∈ H) → H = ⊤

theorem generates (q : Quasi G) (r : Roots π p) (a : Arrow O x y)
    (b : π (r.T x y) ≠ 1) : Generates r := by
  intro H mem
  have z : r.T x y ∉ center G := fun h =>
    b (MonoidHom.mem_ker.mp (r.cover.kernel.symm ▸ h))
  have t : r.T x y ∈ H.normalCore := by
    intro g
    obtain ⟨s,e⟩ := QuotientGroup.mk'_surjective (center (Recognition.Derived O)) (π g)
    rw [r.conj a (s := s) e.symm]
    exact mem (a.image _)
  exact top_unique ((q.generate (inferInstance : H.normalCore.Normal) t z).ge.trans H.normalCore_le)

variable [CharP K p] [Finite K] [Finite W]

theorem Matches.all (h : Matches C m π f) (r : Roots π p)
    (z : LinearModel.ParallelZero (op (ρ.comp f)))
    (ij : i ≠ j) (kl : k ≠ l) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) :
    Parallel r (op ρ) := by
  have s : Separate (minus C l) (plus C k) := neg_left (axes C kl.symm)
  have a : Separate (minus C j) (minus C l) := neg_left (neg_left (axes C jl.symm)).flip
  have b : Separate (minus C j) (plus C k) := neg_left (axes C jk)
  have d : Separate (plus C i) (minus C l) := (neg_left (axes C il.symm)).flip
  have e : Separate (plus C i) (plus C k) := axes C ik
  apply propagate s
  apply spread s.arrow (a.clear b) (d.clear e) (neg_left (axes C ij.symm)).flip.1
  change Apart (op ρ) (r.T (F C j) (E C i)) (r.T (F C l) (E C k))
  rw [h.root r ij,h.root r kl]
  exact z ij kl il jk 1 1

omit [CharP K p] in
theorem restriction [Finite G] [Finite V] [Nontrivial V] [Fact p.Prime] [CharP D p]
    (c : Cover π p) (q : Quasi G) (hi : 35 < finrank K W) (faith : Function.Injective ρ)
    (big : Nat.card V ^ 36 < Nat.card K ^ LinearModel.Levi.budget (depth K W)) :
    CharP K p ∧ ∃ r : Roots π p, Generates r ∧ Parallel r (op ρ) := by
  have a : 16 ≤ depth K W := by unfold depth; omega
  have l : 8 ≤ depth K W := by omega
  obtain ⟨f,h⟩ := levi_lift c (recover O) (by omega)
  obtain ⟨cp,z⟩ := h.parallel (D := D) p faith a big
  obtain ⟨r⟩ := roots c hi
  have t := PolarPair.apart l (by decide : (0 : Fin 8) ≠ 1)
  refine ⟨cp,r,generates q r (root_arrow (recover O) t) ?_,
    h.all r z t (PolarPair.apart l (by decide : (2 : Fin 8) ≠ 3))
      (PolarPair.apart l (by decide)) (PolarPair.apart l (by decide))
      (PolarPair.apart l (by decide)) (PolarPair.apart l (by decide))⟩
  rw [h.root r t]
  exact h.visible t

end QIso.Supplement.PolarModel
