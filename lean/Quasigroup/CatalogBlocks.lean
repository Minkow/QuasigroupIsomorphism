import Quasigroup.CatalogScan
import Quasigroup.CatalogQuestions

/-! Split each tagged question into ordered blocks. Zero is used for the other type of block. The tag still matters for a zero matrix and for an empty shape. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Fourier Cluster Assembly
variable {X : Type s} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
    {V : I → Type a} [∀ i, AddCommGroup (V i)]
    {W : I → Type b} [∀ i, AddCommGroup (W i)]
    [Fintype I] [DecidableEq I]
    (x : X ≃+ (∀ i, V i)) (y : Y ≃+ (∀ i, W i))
    (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) (V i)] [∀ i, Module (ZMod (p i)) (W i)]
    (a : X ≃+ Y) (b : ∀ i, V i ≃+ W i)

def kind : Query X → Bool
  | .inl _ => false
  | .inr _ => true

theorem kind_move (L : Query X) : kind (imageBy a L) = kind L := by cases L <;> rfl

def ordinary (i j : I) : Query X → (V j →+ V i)
  | .inl L => Shared.block x i j L
  | .inr _ => 0

def bilinear (i j : I) : Query X → (V j →+ (V i →+ ZMod (p i)))
  | .inl _ => 0
  | .inr B => entry x p i j B

theorem separated {L M : Query X} (c : kind L = kind M)
    (v : ∀ i j, ordinary x i j L = ordinary x i j M)
    (u : ∀ i j, bilinear x p i j L = bilinear x p i j M) : L = M := by
  cases L <;> cases M
  · exact congrArg Sum.inl (Shared.distinguish x v)
  · contradiction
  · contradiction
  · exact congrArg Sum.inr (Assembly.ext x p u)

omit [Fintype I] in
theorem ordinary_move (z : Aligned x y a b) (i j : I) (L : Query X) :
    ordinary y i j (imageBy a L) = act (b j) (b i) (ordinary x i j L) := by
  cases L with
  | inl L => exact Shared.change x y a b z i j L
  | inr _ => exact (map_zero (act (b j) (b i))).symm

omit [Fintype I] in
theorem bilinear_move (z : Aligned x y a b) (i j : I) (L : Query X) :
    bilinear y p i j (imageBy a L) = act (b j) (out p b i) (bilinear x p i j L) := by
  cases L with
  | inl _ => exact (map_zero (act (b j) (out p b i))).symm
  | inr B => exact cast_entry x p y a b z i j B

end QIso.Catalog

