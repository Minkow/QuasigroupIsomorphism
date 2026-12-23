import Quasigroup.AssemblyChange

/-! A label is a single rectangular array. The family test retains which blocks occur in the same form, including all zero blocks. -/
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

def moved := fun i j => Numbering.move (b j) (out p b i) (B i j)

def dictionary (F : Finset (Form A)) :=
  univ.filter (fun c : Code p n => ∃ X ∈ F, Names e p B X c)

omit [Fintype I] in
theorem names_iff (h : Aligned e f a b) (X : Form A) (c : Code p n) :
    Names f p (moved p b B) (castForm a X) c ↔ Names e p B X c := by
  unfold Names
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [cast_entry e p f a b h,moved,← Numbering.combo_move]
  exact (act _ _).injective.eq_iff

theorem code_mem (c : Code p n) :
    c ∈ dictionary e p B F ↔ ∃ X ∈ F, Names e p B X c := by
  rw [dictionary,mem_filter]
  exact and_iff_right (mem_univ _)

include h in
theorem dictionary_equal (v : ∀ X, X ∈ F ↔ castForm a X ∈ G) :
    dictionary e p B F = dictionary f p (moved p b B) G := by
  ext c
  rw [code_mem,code_mem]
  constructor
  · rintro ⟨X,m,k⟩
    exact ⟨_,(v _).mp m,(names_iff e p f a b B h X c).mpr k⟩
  rintro ⟨Y,m,k⟩
  obtain ⟨X,rfl⟩ := (castForm a).surjective Y
  exact ⟨_,(v _).mpr m,(names_iff e p f a b B h X c).mp k⟩

include h in
theorem paired_by_codes
    (l : ∀ X ∈ F, ∃ c, Names e p B X c)
    (r : ∀ Y ∈ G, ∃ c, Names f p (moved p b B) Y c)
    (k : dictionary e p B F = dictionary f p (moved p b B) G) :
    ∀ X, X ∈ F ↔ castForm a X ∈ G := by
  intro X
  constructor
  · intro m
    obtain ⟨c,v⟩ := l X m
    have j := (code_mem e p B (F := F) c).mpr ⟨X,m,v⟩
    rw [k,code_mem] at j
    obtain ⟨Y,u,w⟩ := j
    rwa [recovered f p _ ((names_iff e p f a b B h X c).mpr v) w]
  intro m
  obtain ⟨c,v⟩ := r _ m
  have j := (code_mem f p _ (F := G) c).mpr ⟨_,m,v⟩
  rw [← k,code_mem] at j
  obtain ⟨Y,u,w⟩ := j
  rwa [recovered e p B ((names_iff e p f a b B h X c).mp v) w]

end QIso.Assembly

