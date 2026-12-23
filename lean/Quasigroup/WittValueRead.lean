import Quasigroup.WittPick
import Quasigroup.WittValues

/-! The projection of a consistent stable table is an additive subgroup. A lookup on a full projection recovers the unique quadratic table. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [AddCommGroup K] [AddCommGroup X]

namespace Values
variable (B : X → X → K)

variable {B} {q : X → K} {T : Finset (X × K)}

def visible (T : Finset (X × K)) : Set X := {x | ∃ a : K, (x,a) ∈ T}

def support (z : (0,0) ∈ T) (s : extend B T = T) : AddSubgroup X :=
  AddSubgroup.ofSub (visible T) ⟨0,0,z⟩ (by
    rintro x ⟨a,u⟩ y ⟨b,v⟩
    rw [←sub_eq_add_neg]
    exact ⟨_,s ▸ (member B T _).mpr (Or.inr ⟨_,u,_,v,rfl⟩)⟩)

omit [AddCommGroup X] [AddCommGroup K] in
theorem seen {x : X} {a : K} (h : (x,a) ∈ T) : x ∈ visible T := ⟨a,h⟩

def read (T : Finset (X × K)) (x : X) :=
  (pick T.toList (fun z => decide (z.1 = x)) (0,0)).2

theorem exact_read (t : Sound q T) {x : X} (u : x ∈ visible T) :
    read T x = q x := by
  obtain ⟨a,h⟩ := u
  obtain ⟨b,c⟩ := picked T.toList (fun z => decide (z.1 = x)) (0,0)
    ⟨(x,a),Finset.mem_toList.mpr h,decide_eq_true rfl⟩
  exact (t _ (Finset.mem_toList.mp b)).trans (congrArg q (of_decide_eq_true c))

end Values

end QIso.Polar

