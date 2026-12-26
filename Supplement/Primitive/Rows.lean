import Supplement.Primitive.Quotient

/-!
# Independent copies of one simple quotient

Index the conjugates by distinct kernels, counted once each. The
point stabilizer supplies representatives because the normal subgroup
is transitive. Consequently the image of its own point stabilizer is
the same subgroup in every coordinate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal]
variable {q : M →* T} {x : X}

structure Rows (q : M →* T) (x : X) where
  atom : Socle.Atom M
  onto : Function.Surjective q
  na : Nonabelian T
  r : ℕ
  pos : 0 < r
  pick : Fin r → G
  fixes : ∀ i, pick i • x = x
  distinct : Function.Injective (fun i => (row q (pick i)).ker)
  covers : ∀ g, ∃ i, (row q (pick i)).ker = (row q g).ker

omit [M.Normal] in
theorem representative [IsPretransitive M X] (x : X) (g : G) :
    ∃ a : M, ∃ b : G, b • x = x ∧ g = a.val*b := by
  obtain ⟨a,h⟩ := exists_smul_eq M x (g • x)
  exact ⟨a,a.val⁻¹*g,by rw [mul_smul,←h]; exact inv_smul_smul a.val x,
    (mul_inv_cancel_left _ _).symm⟩

theorem rows [Finite G] [IsPretransitive M X] (x : X) (a : Socle.Atom M)
    (sur : Function.Surjective q) (na : Nonabelian T) : Nonempty (Rows q x) := by
  let I := Set.range (fun g => (row q g).ker)
  letI : Nonempty I := ⟨⟨_,1,rfl⟩⟩
  letI : Finite I := Set.finite_range _
  let e := (Finite.equivFin I).symm
  have p (i : Fin (Nat.card I)) : ∃ b : G, b • x = x ∧ (row q b).ker = (e i).val := by
    obtain ⟨g,h⟩ := (e i).property
    obtain ⟨m,b,v,rfl⟩ := representative (M := M) x g
    exact ⟨b,v,(row_factor q b m).symm.trans h⟩
  choose f fixes eq using p
  refine ⟨⟨a,sur,na,Nat.card I,Nat.card_pos,f,fixes,?_,?_⟩⟩
  · exact fun i j h => e.injective (Subtype.ext ((eq i).symm.trans (h.trans (eq j))))
  intro g
  obtain ⟨i,t⟩ := e.surjective ⟨_,g,rfl⟩
  exact ⟨i,(eq i).trans (congrArg Subtype.val t)⟩

namespace Rows
variable (D : Rows q x)

def f (i : Fin D.r) := row q (D.pick i)

theorem sur (i : Fin D.r) : Function.Surjective (D.f i) :=
  D.onto.comp (conjugate M (D.pick i)).surjective

def all : M →* (Fin D.r → T) where
  toFun y i := D.f i y
  map_one' := funext fun i => map_one (D.f i)
  map_mul' _ _ := funext fun i => map_mul (D.f i) _ _

variable [IsSimpleGroup T]

theorem injective : Function.Injective D.all := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro y m
  apply Subgroup.mem_bot.mpr
  apply separates D.atom D.onto
  intro g
  obtain ⟨i,t⟩ := D.covers g
  apply MonoidHom.mem_ker.mp
  rw [←t]
  exact MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp m) i)

theorem surjective : Function.Surjective D.all := by
  intro v
  have pairs (i j : Fin D.r) : ∃ g : M, D.f i g = v i ∧ D.f j g = v j := by
    obtain ⟨g,h⟩ := D.sur i (v i)
    by_cases e : i = j
    · subst j; exact ⟨g,h,h⟩
    let c (i : Fin D.r) := Coordinate.ofEpi (D.f i) (D.sur i) D.na
    have k := (c i).distinct (c j) (fun b => e (D.distinct (congrArg Coordinate.K b)))
    rw [(c i).kernel,(c j).kernel] at k
    obtain ⟨a,w⟩ := (visible (D.f j) (D.f i) (D.sur j) (D.sur i) k).1 ((D.f j g)⁻¹*v j)
    change D.f j a.val = _ at w
    exact ⟨g*a.val,by rw [map_mul,h,MonoidHom.mem_ker.mp a.property,mul_one],
      by rw [map_mul,w,mul_inv_cancel_left]⟩
  obtain ⟨g,h⟩ := (pairs_exact (K := fun _ => T) D.f D.sur (fun _ => D.na) v).mpr pairs
  exact ⟨g,funext h⟩

def split : M ≃* (Fin D.r → T) := MulEquiv.ofBijective D.all ⟨D.injective,D.surjective⟩

end Rows

end QIso.Supplement.Primitive
