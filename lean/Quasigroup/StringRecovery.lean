import Quasigroup.RowString

/-! A common period of the vector of counts is sufficient.
Periodic rows of the two colorings need not have the same period.
Aperiodic rows retain their full string in this first criterion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {X : Type w} [AddAction A X] [MulAction G X]
  {R : Type r} [AddCommGroup R] {Z : Type s} {n : ℕ}

open Finset
variable [DecidableEq Z] [Fintype X]

def Compare (F H : R → Z) := F = H ∨ Periodic F ∧ Periodic H

omit [DecidableEq Z] in
theorem Compare.post {F H : R → Z} (h : Compare F H) {W : Type t} (f : Z → W) :
    Compare (fun j => f (F j)) (fun j => f (H j)) := by
  rcases h with rfl|⟨⟨a,na,pa⟩,⟨b,nb,pb⟩⟩
  · exact .inl rfl
  exact .inr ⟨⟨a,na,fun j => congrArg f (pa j)⟩,⟨b,nb,fun j => congrArg f (pb j)⟩⟩

variable [Finite A] [NeZero n] [Module (ZMod n) A] {f h : X → Z}

theorem read_position
    (test : ∀ i : Row A X (ZMod n), Compare (string f i) (string h i))
    (p : Names A X) : ∀ x : X, name A x = p → f x = h x := by
  letI := Fintype.ofFinite (A ⧸ Row.Stab p)
  letI : Module (ZMod n) (A ⧸ Row.Stab p) := AddCommGroup.zmodModule (n := n) fun x => by
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (Row.Stab p) x
    rw [←map_nsmul,ZModModule.char_nsmul_eq_zero n,map_zero]
  have eq (f : X → Z) (φ : (A ⧸ Row.Stab p) →+ ZMod n) (z : Z) :
      counts (fun a => if f (Row.point p a) = z then 1 else 0) φ =
        fun j => string f (Row.word p φ) j z :=
    funext fun j => (Row.reads p f φ j z).symm
  have all : (fun a => f (Row.point p a)) = fun a => h (Row.point p a) := by
    apply recover_colour (n := n)
    intro z φ
    have k := (test (Row.word p φ)).post (fun F => F z)
    rw [←eq f φ z,←eq h φ z] at k
    exact k
  intro x m
  obtain ⟨a,rfl⟩ := Row.point_in p x m
  exact congrFun all a

theorem read_all :
    (∀ i : Row A X (ZMod n), Compare (string f i) (string h i)) ↔ f = h :=
  ⟨fun t => funext fun x => read_position t _ x rfl,
    fun e _ => Or.inl (by rw [e])⟩

namespace Normalizer
variable (d : Normalizer G A X)

theorem reads_match (f h : X → Z) (g : G) :
    (∀ i : Row A X (ZMod n), Compare (string f i)
      (fun j => string h (d.send g i) (j + d.offset g i))) ↔ ∀ x, f x = h (g • x) := by
  simp only [d.transport]
  exact read_all.trans funext_iff

end Normalizer
end QIso.Shifts
