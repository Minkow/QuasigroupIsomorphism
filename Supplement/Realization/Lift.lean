import Supplement.Realization.Cone

/-!
# Lifting a map of points one vector at a time

A lift remembers only the source and target directions. Its scalar
will be fixed by demanding compatibility with vector sums.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Realization
open Module Submodule Polar Isometry Recognition
universe u v
variable {K V W : Type v} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def Joined {P : V → Prop} (X Y Z : Point K P) := Z.line ≤ X.line ⊔ Y.line

theorem joined_iff {P : V → Prop} {X Y Z : Point K P} {x y z : V}
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) (mx : x ∈ X.line) (my : y ∈ Y.line) (mz : z ∈ Z.line) :
    Joined X Y Z ↔ z ∈ plane K x y := by
  rw [Joined,X.span_of_mem nx mx,Y.span_of_mem ny my,Z.span_of_mem nz mz,
    span_singleton_le_iff_mem]
  rfl

structure JoinMap (S : Cone K V) (T : Cone K W) where
  e : Lines S ≃ Lines T
  joins : ∀ X Y Z, Joined X Y Z ↔ Joined (e X) (e Y) (e Z)

structure Lift {S : Cone K V} {T : Cone K W} (f : JoinMap S T) (x : V) (a : W) : Prop where
  nx : x ≠ 0
  na : a ≠ 0
  data : ∃ X : Lines S, x ∈ X.line ∧ a ∈ (f.e X).line

variable {S : Cone K V} {T : Cone K W} {f : JoinMap S T}
  {x y z : V} {a b c : W}

theorem point_valid {X : Lines S} (m : x ∈ X.line) : S.P x := by
  obtain ⟨t,rfl⟩ := X.coord m
  exact S.scale X.good t

theorem Lift.source (h : Lift f x a) : Vertex S x := by
  obtain ⟨X,m,_⟩ := h.data
  exact ⟨point_valid m,h.nx⟩

theorem Lift.target (h : Lift f x a) : Vertex T a := by
  obtain ⟨X,_,m⟩ := h.data
  exact ⟨point_valid m,h.na⟩

theorem Lift.along (h : Lift f x a) {X : Lines S} (m : x ∈ X.line) : a ∈ (f.e X).line := by
  obtain ⟨Y,n,t⟩ := h.data
  rwa [X.same Y h.nx m n]

theorem JoinMap.lift (f : JoinMap S T) (v : Vertex S x) : ∃ a, Lift f x a := by
  let X : Lines S := Point.ofVec K v.nz v.good
  exact ⟨_,v.nz,(f.e X).nz,X,Point.ofVec_mem K v.nz v.good,(f.e X).mem⟩

theorem Lift.rescale (h : Lift f x a) {t : K} (n : t ≠ 0) : Lift f x (t • a) := by
  obtain ⟨X,m,k⟩ := h.data
  exact ⟨h.nx,smul_ne_zero n h.na,X,m,(f.e X).line.smul_mem t k⟩

theorem Lift.shift (h : Lift f x a) {t : K} (n : t ≠ 0) : Lift f (t • x) a := by
  obtain ⟨X,m,k⟩ := h.data
  exact ⟨smul_ne_zero n h.nx,h.na,X,X.line.smul_mem t m,k⟩

theorem Lift.same (h : Lift f x a) (k : Lift f x b) :
    ∃ t : K, t ≠ 0 ∧ a = t • b := by
  obtain ⟨X,m,u⟩ := h.data
  exact (f.e X).transfer _ h.na k.na u (k.along m) rfl

theorem Lift.apart (h : Lift f x a) (k : Lift f y b) (d : Apart K x y) : Apart K a b := by
  obtain ⟨X,m,u⟩ := h.data
  obtain ⟨Y,n,v⟩ := k.data
  intro e
  rw [←(f.e X).span_of_mem h.na u] at e
  have t := f.e.injective ((f.e X).same (f.e Y) k.na e v)
  exact d (by rw [←X.span_of_mem h.nx m,t]; exact n)

theorem Lift.join (h : Lift f x a) (k : Lift f y b) (l : Lift f z c) :
    z ∈ plane K x y ↔ c ∈ plane K a b := by
  obtain ⟨X,m,u⟩ := h.data
  obtain ⟨Y,n,v⟩ := k.data
  obtain ⟨Z,r,t⟩ := l.data
  exact (joined_iff h.nx k.nx l.nx m n r).symm.trans
    ((f.joins X Y Z).trans (joined_iff h.na k.na l.na u v t))

theorem Lift.off (h : Lift f x a) (k : Lift f y b) (l : Lift f z c) (d : z ∉ plane K x y) :
    c ∉ plane K a b := mt (h.join k l).mpr d

end QIso.Supplement.Realization
