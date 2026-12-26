import Supplement.PolarPair.Norm

/-!
# Root groups available in a subgroup
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

def HasShort (H : Subgroup (V ≃ₗ[K] V)) (O : Model K V) (x w : V) :=
  ∃ g ∈ H, Short O x w g

def HasLong (H : Subgroup (V ≃ₗ[K] V)) (O : Model K V) (x : V) (t : K) :=
  ∃ g ∈ H, Long O x t g

def HasSlide (H : Subgroup (V ≃ₗ[K] V)) (O : Model K V) (x w : V) :=
  ∃ g ∈ H, ∃ t, Slide O x w t g

theorem HasShort.mem (a : HasShort H O x w) (b : Short O x w g) : g ∈ H := by
  obtain ⟨f,m,u⟩ := a
  exact (show f = g from LinearEquiv.ext (fun z => (u z).trans (b z).symm)) ▸ m

theorem HasLong.mem (a : HasLong H O x t) (b : Long O x t g) : g ∈ H := by
  obtain ⟨f,m,u⟩ := a
  exact (show f = g from LinearEquiv.ext (fun z => (u z).trans (b z).symm)) ▸ m

theorem HasShort.slide (a : HasShort H O x w) : HasSlide H O x w := by
  obtain ⟨f,m,b⟩ := a
  exact ⟨f,m,0,b.slide⟩

theorem HasShort.swap (a : HasShort H O x w) : HasShort H O w (twist O • x) := by
  obtain ⟨f,m,b⟩ := a
  exact ⟨f,m,b.swap⟩

theorem HasShort.scale {c : K} (a : HasShort H O (c • x) w) :
    HasShort H O x (O.s.σ c • w) := by
  obtain ⟨f,m,b⟩ := a
  exact ⟨f,m,b.scale⟩

theorem HasShort.conj (a : HasShort H O x w) (m : g ∈ H) (u : g ∈ fullGroup O) :
    HasShort H O (g x) (g w) := by
  obtain ⟨f,b,l⟩ := a
  exact ⟨_,H.mul_mem (H.mul_mem m b) (H.inv_mem m),l.conj u⟩

theorem HasSlide.conj (a : HasSlide H O x w) (m : g ∈ H) (u : g ∈ fullGroup O) :
    HasSlide H O (g x) (g w) := by
  obtain ⟨f,b,d,l⟩ := a
  exact ⟨_,H.mul_mem (H.mul_mem m b) (H.inv_mem m),d,l.conj u⟩

theorem HasLong.conj (a : HasLong H O x t) (m : g ∈ H) (u : g ∈ fullGroup O) :
    HasLong H O (g x) t := by
  obtain ⟨f,b,l⟩ := a
  exact ⟨_,H.mul_mem (H.mul_mem m b) (H.inv_mem m),l.conj u⟩

theorem HasSlide.add (a : HasSlide H O x w) (b : HasSlide H O x z)
    (s : Singular O x) (u : O.B x w = 0) (v : O.B x z = 0) : HasSlide H O x (w+z) := by
  obtain ⟨g,r,d,p⟩ := a
  obtain ⟨h,l,t,q⟩ := b
  exact ⟨_,H.mul_mem r l,_,p.mul q s u v⟩

theorem HasShort.add (a : HasShort H O x w) (b : HasShort H O x z)
    (s : Singular O x) (u : O.B x w = 0) (v : O.B x z = 0) (m : O.B w z = 0) :
    HasShort H O x (w+z) := by
  obtain ⟨g,r,p⟩ := a
  obtain ⟨h,l,q⟩ := b
  exact ⟨_,H.mul_mem r l,p.mul q s u v m⟩

theorem HasLong.sub (a : HasLong H O x t) (b : HasLong H O x d) (s : Singular O x) :
    HasLong H O x (t-d) := by
  obtain ⟨g,r,p⟩ := a
  obtain ⟨h,l,q⟩ := b
  exact ⟨_,H.mul_mem r (H.inv_mem l),p.slide.difference q.slide s (O.B.zero_right _)⟩

theorem seed_all (r : Seed O d) (s : Singular O x)
    (maps : ∀ c : K, c ≠ 0 → ∃ g ∈ H, g ∈ fullGroup O ∧ g x = c • x)
    (a : HasLong H O x d) : ∀ t, Admits O t → HasLong H O x t := by
  have u (c : K) : HasLong H O x (d*c*O.s.σ c) := by
    by_cases e : c = 0
    · rw [e,mul_zero,zero_mul]
      exact ⟨1,H.one_mem,zero_long O x⟩
    obtain ⟨g,m,i,k⟩ := maps c e
    have y := a.conj m i
    rw [k] at y
    obtain ⟨f,b,l⟩ := y
    exact ⟨f,b,l.scale⟩
  intro t ht
  obtain ⟨a,b,c,rfl⟩ := r.covers t ht
  exact ((u a).sub (u b) s).sub (u c) s

end QIso.Supplement.PolarPair
