import Quasigroup.AssemblyLabels

/-! Precisely the members of each center list are recovered. The code test compares whole centers within each named relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts
universe u v w s t i j
variable {A : Type u} [AddCommGroup A] {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (e : A ≃+ (∀ i, V i))
variable (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
open Cluster
variable {U : Type s} [AddCommGroup U] {W : I → Type t}
  [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)]
  (f : U ≃+ (∀ i, W i))
  (a : A ≃+ U) (b : ∀ i, V i ≃+ W i)
variable (h : Aligned e f a b)
variable {n : I → I → ℕ}
  (B : ∀ i j, Fin (n i j) → V j →+ (V i →+ ZMod (p i)))
  {F : Finset (Form A)} {G : Finset (Form U)}
variable (M : ∀ i, Finset (A →+ (V i →+ ZMod (p i))))
  (N : ∀ i, Finset (U →+ (W i →+ ZMod (p i))))

def lane (i : I) := (M i).image (lift e p i)

omit [Fintype I] in
theorem lift_inj (i : I) : Function.Injective (lift e p i) := by
  intro L H v
  apply AddMonoidHom.ext
  intro x
  rw [← self e p i L x,v,self]

omit [Fintype I] in
theorem member (i : I) (L : A →+ (V i →+ ZMod (p i))) :
    lift e p i L ∈ lane e p M i ↔ L ∈ M i :=
  ⟨fun h => by
    obtain ⟨K,v,m⟩ := mem_image.mp h
    exact lift_inj e p i m ▸ v,mem_image_of_mem _⟩

theorem lane_code (s : Spans e p M B) (i : I) :
    ∀ X ∈ lane e p M i, ∃ c, Names e p B X c := by
  intro X x
  apply complete e p M B s
  exact AddSubgroup.subset_closure (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,x⟩))

include h in
omit [Fintype I] [DecidableEq I] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, Module (ZMod (p i)) (W i)] in
theorem lane_move (i : I) (v : Paired a (out p b i) (M i) (N i)) :
    ∀ X, X ∈ lane e p M i ↔ castForm a X ∈ lane f p N i := by
  intro X
  constructor
  · intro m
    obtain ⟨L,u,rfl⟩ := mem_image.mp m
    rw [cast_lift e p f a b h]
    exact mem_image_of_mem _ ((v L).mp u)
  intro m
  obtain ⟨H,u,j⟩ := mem_image.mp m
  obtain ⟨L,rfl⟩ := (act a (out p b i)).surjective H
  rw [← cast_lift e p f a b h] at j
  exact mem_image.mpr ⟨_,(v L).mpr u,(castForm a).injective j⟩

include h in
theorem exact_rows (s : Spans e p M B) (t : Spans f p N (moved p b B)) (i : I) :
    dictionary e p B (lane e p M i) = dictionary f p (moved p b B) (lane f p N i) ↔
    Paired a (out p b i) (M i) (N i) := by
  constructor
  · intro k L
    have u := paired_by_codes e p f a b h B (lane_code e p B M s i)
      (lane_code f p _ N t i) k (lift e p i L)
    rwa [member,cast_lift e p f a b h,member] at u
  exact fun v => dictionary_equal e p f a b h B (lane_move e p f a b h M N i v)

end QIso.Assembly

