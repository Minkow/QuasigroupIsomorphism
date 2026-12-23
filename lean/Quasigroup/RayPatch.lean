import Quasigroup.PlaneAlgebra
import Quasigroup.CircuitLine

/-! A local projective model of a closed part of a simple matroid.
Patches need not have common coordinate fields or chosen bases. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective
open Geometry Geometry.Rank Finset Submodule
universe u
variable {X : Type u} [DecidableEq X]

structure Frame (X : Type u) [DecidableEq X] where
  N : Rank X
  live : ∀ d, ¬N.Has ∅ d
  simple : ∀ a b : X, N.Has {a} b → a = b
  a : X
  b : X
  c : X
  refMark : N.Interior ∅ a b c
  fixed : Finset X
  first : a ∈ fixed
  second : b ∈ fixed
  rich : 4 ≤ N.r fixed

variable {B : Frame X} {x y z t : X}

theorem Frame.distinct (B : Frame X) (ne : x ≠ y) : B.N.Apart ∅ x y :=
  ⟨B.live x,fun p => ne (B.simple x y p)⟩

theorem Frame.ab (B : Frame X) : B.a ≠ B.b := B.refMark.endpoints.ne

def Frame.ref (B : Frame X) (x : X) := if x = B.a then B.b else B.a

theorem Frame.other (B : Frame X) (x : X) : B.ref x ≠ x := by
  unfold ref
  split
  · next e => rw [e]; exact B.ab.symm
  · exact Ne.symm ‹x ≠ B.a›

/-- Only one reference can enlarge the line spanned by the inputs.
If the first reference is on it, adjoin the second. Otherwise
none of the directions on the line needs the second reference. -/
theorem Frame.fresh (B : Frame X) (x y : X) :
    ∃ t ∈ B.fixed, ¬B.N.Has {x,y} t ∧
      ∀ d, B.N.Has {x,y} d → ¬B.N.Has {B.ref d,d} t := by
  let z := if B.N.Has {x,y} B.a then B.b else B.a
  have small : ({z,x,y} : Finset X).card ≤ 3 := card_le_three
  obtain ⟨t,h,f⟩ := B.N.large B.rich (Nat.lt_succ_of_le small)
  refine ⟨t,h,fun p => f (p.up (subset_insert _ _)),?_⟩
  intro d hd ht
  have a : B.N.Has {z,x,y} (B.ref d) := by
    by_cases ha : B.N.Has {x,y} B.a
    · unfold Frame.ref
      split
      · exact B.N.member (by simp [z,ha])
      exact ha.up (subset_insert _ _)
    have ne : d ≠ B.a := fun e => ha (e ▸ hd)
    exact B.N.member (by simp [Frame.ref,ne,z,ha])
  exact f (ht.replace (((B.N.spans_of_subset (empty_subset _)).with_point
    (hd.up (subset_insert z _))).with_point a))

structure Patch (B : Frame X) where
  K : Type
  [field : Field K]
  [finite : Fintype K]
  V : Type
  [group : AddCommGroup V]
  [moduleK : Module K V]
  area : Finset X
  frame : B.fixed ⊆ area
  closed : ∀ {S : Finset X} {x : X}, S ⊆ area → B.N.Has S x → x ∈ area
  f : X → V
  nz : ∀ x ∈ area, f x ≠ 0
  covers : ∀ v : V, v ≠ 0 → ∃ x ∈ area, ∃ k : K, k • f x = v
  span : ∀ S ⊆ area, ∀ x ∈ area, B.N.Has S x ↔ f x ∈ coord K f S

attribute [instance] Patch.field Patch.finite Patch.group Patch.moduleK

namespace Patch
variable {F : Patch B}

structure Ray (F : Patch B) (x : X) (v : F.V) : Prop where
  mem : x ∈ F.area
  ne : v ≠ 0
  along : ∃ k : F.K, k • F.f x = v

theorem given (F : Patch B) (hx : x ∈ F.area) : F.Ray x (F.f x) :=
  ⟨hx,F.nz x hx,1,one_smul _ _⟩

theorem ray_of_ne (F : Patch B) {v : F.V} (ne : v ≠ 0) : ∃ x, F.Ray x v := by
  obtain ⟨x,h,c⟩ := F.covers v ne
  exact ⟨x,h,ne,c⟩

theorem origin (F : Patch B) : F.Ray B.a (F.f B.a) := F.given (F.frame B.first)

theorem on_one (F : Patch B) (hx : x ∈ F.area) (hy : y ∈ F.area) :
    B.N.Has {x} y ↔ ∃ k : F.K, k • F.f x = F.f y := by
  rw [F.span _ (singleton_subset_iff.mpr hx) _ hy,coord,coe_singleton,Set.image_singleton,
    mem_span_singleton]

theorem on_two (F : Patch B) (hx : x ∈ F.area) (hy : y ∈ F.area) (hz : z ∈ F.area) :
    B.N.Has {x,y} z ↔ Plane F.K (F.f x) (F.f y) (F.f z) := by
  rw [F.span _ (insert_subset hx (singleton_subset_iff.mpr hy)) _ hz,coord,coe_insert,
    coe_singleton,Set.image_insert_eq,Set.image_singleton,plane_iff]

namespace Ray
variable {v w q : F.V}

theorem factor (h : F.Ray x v) : ∃ k : F.K, k ≠ 0 ∧ k • F.f x = v := by
  obtain ⟨k,e⟩ := h.along
  exact ⟨k,fun z => h.ne (e.symm.trans (by rw [z,zero_smul])),e⟩

theorem scale (h : F.Ray x v) {k : F.K} (ne : k ≠ 0) : F.Ray x (k • v) := by
  obtain ⟨a,rfl⟩ := h.along
  exact ⟨h.mem,smul_ne_zero ne h.ne,k*a,mul_smul _ _ _⟩

theorem unscale {k : F.K} (h : F.Ray x (k • v)) (ne : k ≠ (0:F.K)) : F.Ray x v := by
  simpa [inv_smul_smul₀ ne] using h.scale (inv_ne_zero ne)

theorem transport (h : F.Ray x v) (e : ∃ t : F.K, t • v = w) (nz : w ≠ 0) : F.Ray x w := by
  obtain ⟨a,rfl⟩ := e
  exact h.scale (fun z => nz (by rw [z,zero_smul]))

theorem same (h : F.Ray x v) (g : F.Ray y v) : x = y := by
  obtain ⟨a,_,e⟩ := h.factor
  obtain ⟨b,hb,f⟩ := g.factor
  exact B.simple _ _ ((F.on_one h.mem g.mem).mpr
    ⟨b⁻¹*a,by rw [mul_smul,e,← f,inv_smul_smul₀ hb]⟩)

theorem proportional (h : F.Ray x v) (g : F.Ray x w) : ∃ k : F.K, k • v = w := by
  obtain ⟨a,ha,e⟩ := h.factor
  obtain ⟨b,_,f⟩ := g.factor
  exact ⟨b*a⁻¹,by rw [mul_smul,← e,inv_smul_smul₀ ha,f]⟩

theorem independent (h : F.Ray x v) (g : F.Ray y w) (ne : x ≠ y) : FreeTwo F.K v w :=
  ⟨h.ne,fun e => ne ((h.transport e g.ne).same g)⟩

end Ray
end Patch
end QIso.Projective
