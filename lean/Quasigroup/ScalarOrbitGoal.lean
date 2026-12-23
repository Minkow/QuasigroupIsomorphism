import Quasigroup.FlattenComplete
import Quasigroup.QuerySeries

/-! Transport of a function on a group set is a coset goal, even if the action has a kernel. The source stabilizer is independent of the target. -/
set_option autoImplicit false
namespace QIso.ScalarOrbit
open Short Glue Schreier Flatten
universe u v w a b i j
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] {n : ℕ}

section
variable {U : Type a} [MulAction G U] {Z : Type b}

def Matches (f h : U → Z) (g : G) : Prop := ∀ x, f x = h (g • x)

def stabilizer (G : Type u) [Group G] [MulAction G U] (f : U → Z) : Subgroup G where
  carrier := {g | Matches f f g}
  one_mem' x := by rw [one_smul]
  mul_mem' {g h} a b x := by rw [mul_smul]; exact (b x).trans (a _)
  inv_mem' {g} a x := by simpa only [smul_inv_smul] using (a (g⁻¹ • x)).symm

def goal (G : Type u) [Group G] [MulAction G U] (f h : U → Z) : Goal G where
  source := stabilizer G f
  accepts := Matches f h
  cosets r y g := by
    change Matches f h g ↔ Matches f f (r⁻¹*g)
    exact forall_congr' fun x => by
      rw [y ((r⁻¹*g) • x),← mul_smul,mul_inv_cancel_left]

end

variable (q r : Scalar X n)

def polar (q : Scalar X n) (x : X × X) := q.polar x.1 x.2

def base (G : Type u) [Group G] [DistribMulAction G X] :=
  goal G (polar q) (polar r)

def exact (G : Type u) [Group G] [DistribMulAction G X] :=
  goal G q.value r.value

theorem basic (g : G) :
    (base q r G).accepts g ↔ ∀ x y, q.polar x y = r.polar (g • x) (g • y) :=
  ⟨fun h x y => h (x,y),fun h p => h p.1 p.2⟩

theorem weaker (g : G) (h : (exact q r G).accepts g) : (base q r G).accepts g := by
  rw [basic]
  intro x y
  change q.value (x+y) - q.value x - q.value y =
    r.value (g • x + g • y) - r.value (g • x) - r.value (g • y)
  rw [h,h,h,smul_add]

end QIso.ScalarOrbit

