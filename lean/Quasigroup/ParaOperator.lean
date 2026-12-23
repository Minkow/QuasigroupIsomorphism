import Quasigroup.ParaNatural

/-! Read additive operators one prime-field entry at a time. The two
arguments of the conjugation action play different roles. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

abbrev Op (I K : Type*) [AddCommGroup K] := AddMonoid.End (I → K)
variable {F : Matrix I I K → Op I K}

def turn (d e : Side) (s : Shape K) (k i : I) (t : K) (f : Op I K) : Op I K :=
  (d.shear s k i t).comp (f.comp (e.shear s k i (-t)))

theorem turn_apply (v : I → K) (f : Op I K) :
    turn d e s k i t f v = d.vec s k i t (f (e.vec s k i (-t) v)) := rfl

theorem turn_zero (d e : Side) (s : Shape K) (k i : I) (t : K) : turn d e s k i t 0 = 0 :=
  AddMonoidHom.ext fun v => (turn_apply v 0).trans (map_zero _)

def entry (r c : I) (u : K) : Op I K →+ K where
  toFun f := f (Pi.single c u) r
  map_zero' := rfl
  map_add' _ _ := rfl

theorem unchanged {r c : I} (r0 : r ≠ d.dst k i) (c0 : e.src k i ≠ c) (u : K) (f : Op I K) :
    entry r c u (turn d e s k i t f) = entry r c u f := by
  change turn d e s k i t f _ r = f _ r
  rw [turn_apply,d.away s _ _ r0,e.fixed s _ _ c0]

theorem test_entries [Fintype I] {f g : Op I K} (h : ∀ r c u, entry r c u f = entry r c u g) :
    f = g := by
  apply AddMonoidHom.ext
  intro v
  conv_lhs => rw [← Finset.univ_sum_single v,map_sum]
  conv_rhs => rw [← Finset.univ_sum_single v,map_sum]
  exact Finset.sum_congr rfl (fun c _ => funext fun r => h r c _)

variable [Fintype I] (h : Rule s (turn d e s) F) (large : 5 ≤ Fintype.card I)
include h large

theorem support (i j r c : I) (u z : K) (nz : entry r c u (F (s.pair i j z)) ≠ 0) :
    (d = .pos ∧ r = i) ∨ (e = .neg ∧ c = i) := by
  by_contra! bad
  apply nz
  refine h.vanish large i j r c (entry r c u) ?_ z
  intro l hr hc f
  apply unchanged
  · cases d
    · exact bad.1 rfl
    · exact hr.symm
  cases e
  · exact hc
  · exact (bad.2 rfl).symm

theorem double_support {r c : I} (ij : i ≠ j) (u z : K)
    (nz : entry r c u (F (s.pair i j z)) ≠ 0) :
    d = .pos ∧ e = .neg ∧ ((r = i ∧ c = j) ∨ (r = j ∧ c = i)) := by
  have a := support h large i j r c u z nz
  rw [s.exchange] at nz
  have b := support h large j i r c u _ nz
  rcases a with ⟨a,x⟩|⟨a,x⟩ <;> rcases b with ⟨b,y⟩|⟨b,y⟩
  · exact (ij (x.symm.trans y)).elim
  · exact ⟨a,b,.inl ⟨x,y⟩⟩
  · exact ⟨b,a,.inr ⟨y,x⟩⟩
  exact (ij (x.symm.trans y)).elim

theorem nonupper (bad : d ≠ .pos ∨ e ≠ .neg)
    (X : Matrix I I K) (m : s.Good X) : F X = 0 := by
  refine h.expand large (turn_zero d e s) ?_ X m
  intro i j ij z
  apply test_entries
  intro r c u
  rw [map_zero]
  by_contra nz
  have a := double_support h large ij _ _ nz
  exact bad.elim (· a.1) (· a.2.1)

end QIso.Parabolic
