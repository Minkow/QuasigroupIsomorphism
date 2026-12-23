import Quasigroup.CatalogProgram

/-! The two kinds of questions are tagged. Both ordinary matrices and polar forms extend by zero, with a left inverse that restricts them to the smaller shape. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
open Fourier
variable {X : Type a} {Y : Type b} {U : Type s} {V : Type t}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]

abbrev Query (X : Type a) [AddCommGroup X] := (X →+ X) ⊕ Form X

def imageBy (a : X ≃+ Y) : Query X → Query Y :=
  Sum.map (Cluster.act a a) (Assembly.castForm a)

def pull (p : X →+ Y) (B : Form Y) : Form X :=
  AddMonoidHom.mk' (fun x => (B (p x)).compAddMonoidHom p) (by
    intro x y
    ext z
    simp)

theorem at_pull (p : X →+ Y) (B : Form Y) (x y : X) :
    pull p B x y = B (p x) (p y) := rfl

def extend (i : X →+ Y) (p : Y →+ X) : Query X → Query Y :=
  Sum.map (fun L => i.comp (L.comp p)) (pull p)

theorem retract {i : X →+ Y} {p : Y →+ X} (z : ∀ x, p (i x) = x) (q : Query X) :
    extend p i (extend i p q) = q := by
  cases q with
  | inl L =>
    apply congrArg Sum.inl
    ext x
    change p (i (L (p (i x)))) = L x
    rw [z,z]
  | inr B =>
    apply congrArg Sum.inr
    ext x y
    change B (p (i x)) (p (i y)) = B x y
    rw [z,z]

theorem commute {i : X →+ Y} {p : Y →+ X} {j : U →+ V} {q : V →+ U}
    {a : X ≃+ U} {b : Y ≃+ V}
    (u : ∀ x, b (i x) = j (a x)) (v : ∀ y, q (b y) = a (p y)) (L : Query X) :
    imageBy b (extend i p L) = extend j q (imageBy a L) := by
  cases L with
  | inl L =>
    apply congrArg Sum.inl
    ext x
    obtain ⟨y,rfl⟩ := b.surjective x
    change Cluster.act b b (i.comp (L.comp p)) (b y) =
      j (Cluster.act a a L (q (b y)))
    rw [Cluster.square,v,Cluster.square]
    exact u _
  | inr B =>
    apply congrArg Sum.inr
    ext x y
    obtain ⟨x,rfl⟩ := b.surjective x
    obtain ⟨y,rfl⟩ := b.surjective y
    change Assembly.castForm b (pull p B) (b x) (b y) =
      Assembly.castForm a B (q (b x)) (q (b y))
    rw [Assembly.cast_at,v,v,Assembly.cast_at,at_pull]

end QIso.Catalog

