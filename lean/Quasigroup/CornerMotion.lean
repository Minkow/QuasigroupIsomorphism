import Quasigroup.CornerIdeal

/-! Two-transitivity is needed only for elementary products. No
choice of compatible transports across different products is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

variable {s : R}

def elementary (B : Frame R I) (L : ℕ → AddSubgroup R) : Set R :=
  {s | Renames L s ∧ Reversible L s ∧ ∀ i, Still B s i ∨ ∃ j a b, Local B s i j a b}

def Moves (B : Frame R I) (s : R) (i j : I) : Prop :=
  B.g j*s = B.g i ∧ s*B.f i = B.f j

def Fix (B : Frame R I) (s : R) : Prop := B.o*s = B.o ∧ s*B.o = B.o

def Mobile (B : Frame R I) (L : ℕ → AddSubgroup R) : Prop :=
  ∀ i j u v, i ≠ j → u ≠ v → ∃ s ∈ Submonoid.closure (elementary B L),
    Fix B s ∧ Moves B s i u ∧ Moves B s j v

theorem through (e : y*s = s*x) (g f g' f' : R) (p : g'*s = g) (q : s*f = f') :
    g'*y*f' = g*x*f := by
  rw [←q,←mul_assoc,mul_assoc g' y,e,←mul_assoc,p]

theorem renamed (m : s ∈ Submonoid.closure (elementary B L)) : Renames L s := by
  induction m using Submonoid.closure_induction with
  | mem s p => exact p.1
  | one => exact fun x t => ⟨x,t,by simp⟩
  | mul a b _ _ f g =>
    intro x v
    obtain ⟨y,h,p⟩ := g x v
    obtain ⟨z,k,q⟩ := f y h
    exact ⟨z,k,by rw [←mul_assoc,q,mul_assoc,p,mul_assoc]⟩

namespace Mobile
variable (d : Mobile B L)
include d

theorem off : Off B L := by
  intro x m i j p u v q
  obtain ⟨s,k,_,r,t⟩ := d _ _ _ _ p q
  obtain ⟨y,h,e⟩ := renamed k x m
  exact ⟨y,h,through e _ _ _ _ r.1 t.2⟩

theorem one (i j : I) : ∃ s ∈ Submonoid.closure (elementary B L), Fix B s ∧ Moves B s i j := by
  obtain ⟨k,a,b⟩ := B.fresh i j
  obtain ⟨s,h,p,q,_⟩ := d _ _ _ _ a b
  exact ⟨s,h,p,q⟩

theorem row (x : R) (m : x ∈ L 1) (i j : I) :
    ∃ y ∈ L 1, B.g j*y*B.o = B.g i*x*B.o := by
  obtain ⟨_,k,r,t⟩ := d.one i j
  obtain ⟨y,h,e⟩ := renamed k x m
  exact ⟨y,h,through e _ _ _ _ t.1 r.2⟩

theorem col (x : R) (m : x ∈ L 1) (i j : I) :
    ∃ y ∈ L 1, B.o*y*B.f j = B.o*x*B.f i := by
  obtain ⟨_,k,r,t⟩ := d.one i j
  obtain ⟨y,h,e⟩ := renamed k x m
  exact ⟨y,h,through e _ _ _ _ r.1 t.2⟩

end Mobile

end QIso.Corners
