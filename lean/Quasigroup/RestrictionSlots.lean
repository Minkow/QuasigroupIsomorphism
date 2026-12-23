import Quasigroup.RestrictionProject

/-! Any property of a slot and its entire family of component maps survives deleting the graph coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Restriction
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration GraphCover
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {J : Type w} {Z : Type v}
variable {L : Type w}
open Panel

theorem projection (P : Slot.{u,w} L → Prop) (e₀ : Move s t) (f : L → Move s t)
    (u : Every P e₀ f) (g : Chart s) :
    Every P (project e₀ e₀ g) (fun i => project e₀ (f i) g) := by
  induction e₀ with
  | nil => cases g
  | @cons B C s t c e ih =>
    let d (i : L) := Panel.head (f i)
    let k (i : L) := Panel.tail (f i)
    have eq : f = fun i => .cons (d i) (k i) := by
      funext i
      unfold d k
      cases f i
      rfl
    rw [eq] at u ⊢
    have rest : Every P e k := by
      intro p
      simpa only [Panel.next] using u (.next p)
    cases g with
    | last a => exact rest
    | old g =>
      intro p
      cases p with
      | here =>
        change P (slot (.cons c (project e e g))
          (fun i => .cons (d i) (project e (k i) g)) .here)
        rw [Panel.first]
        simpa only [Panel.first] using u .here
      | next p =>
        change P (slot (.cons c (project e e g))
          (fun i => .cons (d i) (project e (k i) g)) (.next p))
        rw [Panel.next]
        exact ih k rest g p

def Supported (W d n : ℕ) (η ζ : ℝ) (R : L → Prop) (M : Slot.{u,w} L) : Prop :=
  ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ _ : Module (ZMod p) M.src.V, ∃ _ : Module (ZMod p) M.dst.V,
    p ≤ 2^W ∧ p ∣ n ∧
    ((2:ℝ)^(20*η*d) ≤ Fintype.card M.src.V ∧ Fintype.card M.src.V ≤ 2^d) ∧
    ¬ Exit p d η ζ (fun u => ∃ i, R i ∧ u = M.action i)

def Regular (G : Finset (Cell t → Z)) (F : Cell s → Z) (e₀ : Move s t)
    (n W d : ℕ) (η ζ : ℝ) :=
  Every (Supported W d n η ζ (allowed G F id)) e₀ id

theorem child {G : Finset (Cell t → Z)} {F : Cell s → Z} {e₀ : Move s t}
    (u : Regular G F e₀ n W d η ζ) (g : Chart s)
    {U : Finset (Cell (e₀.send g).domain → Z)}
    (a : ∀ e, allowed G F id e → allowed U (Plot.restrict F g) id (project e₀ e g)) :
    Regular U (Plot.restrict F g) (project e₀ e₀ g) n W d η ζ := by
  intro i
  obtain ⟨p,hp,A,B,h,b,w,y⟩ := projection _ e₀ id u g i
  letI : Module (ZMod p) (slot (project e₀ e₀ g) id i).src.V := A
  letI : Module (ZMod p) (slot (project e₀ e₀ g) id i).dst.V := B
  refine ⟨p,hp,A,B,h,b,w,fun v => y (v.restrict ?_)⟩
  rintro _ ⟨e,h,rfl⟩
  exact ⟨project e₀ e g,a e h,rfl⟩

end QIso.Restriction

