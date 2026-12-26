import Supplement.PolarModel.Entry

/-!
# Additivity on singular lines

Only the first factor of the chain changes. This establishes
prime-field additivity, without assigning a scalar action of K to V.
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
  {s t : Recognition.Derived O}
variable {P Q L M : Pair O}
variable {R : G →* Ops V} {r : Roots π p}

theorem Gap.scale (g : Gap x y P Q) (c : K) : Gap (c • x) y P Q :=
  ⟨⟨g.left.1.scale c,g.left.2⟩,⟨g.right.1.scale c,g.right.2⟩,g.sep⟩

variable [Finite K] [Finite W]
namespace Parallel
variable (u : Parallel r R)
include u

theorem add_entry (s : Singular O x) (t : Singular O y) (c d : K) :
    entry r R ((c+d) • x) y = entry r R (c • x) y + entry r R (d • x) y := by
  obtain ⟨P,Q,h⟩ := gap r.high O x y
  have l := h.left.1.left s
  have e : O.B (c • x) (d • x) = 0 := by rw [O.B.scale,O.B.scale_left,s.1,mul_zero,mul_zero]
  rw [u.read (s.scale _) t (h.scale _),u.read (s.scale _) t (h.scale _),
    u.read (s.scale _) t (h.scale _),chain,add_smul,u.add (l.scale c) (l.scale d) e,
    add_mul,add_mul]
  rfl

theorem zero (t : Singular O y) : entry r R 0 y = 0 := by
  obtain ⟨P,Q,h⟩ := gap r.high O 0 y
  rw [u.read (origin O) t h,chain,δ_zero r R (snd P),zero_mul,zero_mul]

theorem neg (s : Singular O x) (t : Singular O y) (c : K) :
    entry r R ((-c) • x) y = -entry r R (c • x) y := by
  apply eq_neg_of_add_eq_zero_left
  rw [←u.add_entry s t,neg_add_cancel,zero_smul,u.zero t]

theorem sub (s : Singular O x) (t : Singular O y) (c d : K) :
    entry r R ((c-d) • x) y = entry r R (c • x) y - entry r R (d • x) y := by
  rw [sub_eq_add_neg,u.add_entry s t,u.neg s t,sub_eq_add_neg]

end Parallel
end QIso.Supplement.PolarModel
