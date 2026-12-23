import Quasigroup.SharedShape

/-! A move is determined on every narrow endomorphism as soon as it is determined on all narrow ordered blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shared
open Finset
universe u v w i j s t a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
  {R : Ω → Prop} {D : J → Ω → Prop} {n m k r : ℕ} {f : Ω → A} {g : Ω → B}
open Plot Palette Numbering.Paper
open scoped Forecast Panel
variable {p d T W : ℕ} {η ζ : ℝ}
    {s t s' t' : Shape.{a}} {Z : Type b}
    {e₀ : Move s t} {F : Cell s → Z} {G : Finset (Cell t → Z)}
variable {e e' : Move s t}
open Cluster

section Rectangle
open Assembly
variable {X : Type s} [AddCommGroup X] {U : Type t} [AddCommGroup U]
    {V : I → Type v} [∀ i, AddCommGroup (V i)]
    {Y : I → Type w} [∀ i, AddCommGroup (Y i)]
    [Fintype I] [DecidableEq I]
    (x : X ≃+ (∀ i, V i)) (y : U ≃+ (∀ i, Y i))
    (a : X ≃+ U) (c : ∀ i, V i ≃+ Y i)

def block (i j : I) (L : X →+ X) := (get x i).comp (L.comp (put x j))

theorem distinguish {L M : X →+ X}
    (h : ∀ i j, block x i j L = block x i j M) : L = M := by
  apply axis_ext x
  intro j u
  apply x.injective
  funext i
  exact DFunLike.congr_fun (h i j) u

omit [Fintype I] in
theorem change (z : Aligned x y a c) (i j : I) (L : X →+ X) :
    block y i j (act a a L) = act (c j) (c i) (block x i j L) := by
  ext u
  obtain ⟨v,rfl⟩ := (c j).surjective u
  rw [Cluster.square]
  change get y i (act a a L (put y j (c j v))) = _
  rw [← put_at x y a c z,Cluster.square,z]
  rfl

end Rectangle

theorem ordinary (h : Same G F e₀ k e e') (L : Cell s →+ Cell s)
    (v : Narrow (rel G F) k (fun d => act d.act d.act L)) :
    act e.act e.act L = act e'.act e'.act L := by
  apply distinguish (Panel.target e₀)
  intro i j
  have eq (m : Move s t) := change (Panel.product s) (Panel.target e₀) m.act
    (Panel.components e₀ m) (Panel.aligns e₀ m) i j L
  rw [eq,eq]
  refine (h j i).1 (block (Panel.product s) i j L) ?_
  have z := v.map (block (Panel.target e₀) i j)
  simp_rw [eq] at z
  exact z

end QIso.Shared

