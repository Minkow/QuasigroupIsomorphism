import Quasigroup.CatalogGather

/-! A decoder can inspect a target and a tentative assignment. Its correctness is required on genuine assignments only. In particular a failed lookup cannot remove a sound assignment. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
variable {X : Type a} {Y : Type b} {V : I → Type c}

structure Program (J : Type v) (A : Type w) (B : Type i) (X : Type a) where
  pool : Pool J A B
  read : J → (A → B) → Option X

def Sound (D : J → Ω → Prop) (eval : Ω → A → B) (k : ℕ)
    (p : Program J A B X) (f : Ω → X) :=
  Good D eval k p.pool ∧
  ∀ j e a, D j e → Agrees p.pool a (eval e) → p.read j a = some (f e)

def Program.pure (x : X) : Program J A B X := ⟨empty _ _ _,fun _ _ => some x⟩

theorem pure_sound (x : X) : Sound D eval k (.pure x) (fun _ => x) :=
  ⟨empty_good,fun _ _ _ _ _ => rfl⟩

def Program.change (p : Program J A B X) (f : X → Option Y) : Program J A B Y :=
  ⟨p.pool,fun j a => (p.read j a).bind f⟩

theorem Sound.change {p : Program J A B X} {f : Ω → X} {g : Ω → Y}
    (h : Sound D eval k p f) (l : X → Option Y) (v : ∀ e, l (f e) = some (g e)) :
    Sound D eval k (p.change l) g :=
  ⟨h.1,fun j e a m z => by simp [Program.change,h.2 j e a m z,v e]⟩

def Program.pair (p : Program J A B X) (q : Program J A B Y) : Program J A B (X × Y) :=
  ⟨append p.pool q.pool,fun j a => match p.read j a, q.read j a with
    | some x,some y => some (x,y)
    | _,_ => none⟩

theorem Sound.pair {p : Program J A B X} {f : Ω → X} {g : Ω → Y}
    {q : Program J A B Y} (h : Sound D eval k p f) (v : Sound D eval k q g) :
    Sound D eval k (p.pair q) (fun e => (f e,g e)) := by
  refine ⟨together h.1 v.1,?_⟩
  intro j e a m z
  obtain ⟨u,w⟩ := both.mp z
  simp only [Program.pair,h.2 j e a m u,v.2 j e a m w]

def collect (f : ∀ i, Option (V i)) : Option (∀ i, V i) :=
  if h : ∀ i, (f i).isSome then some (fun i => (f i).get (h i)) else none

theorem collected {f : ∀ i, Option (V i)} {v : ∀ i, V i}
    (h : ∀ i, f i = some (v i)) : collect f = some v := by
  rw [funext h]
  simp [collect]

variable [Fintype I]

def Program.all (p : ∀ i, Program J A B (V i)) : Program J A B (∀ i, V i) :=
  ⟨gather (fun i => (p i).pool),fun j a => collect (fun i => (p i).read j a)⟩

theorem all_sound {p : ∀ i, Program J A B (V i)} {v : ∀ i, Ω → V i}
    (h : ∀ i, Sound D eval k (p i) (v i)) :
    Sound D eval k (.all p) (fun e i => v i e) := by
  refine ⟨gather_good (fun i => (h i).1),?_⟩
  intro j e a m z
  apply collected
  exact fun i => (h i).2 j e a m (each.mp z i)

end QIso.Catalog

