import Quasigroup.SharedRated

/-! A common target subgroup of polar forms bounds the image count of each source form. Only actual transports are required to identify the two subgroups. -/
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
open Fourier Predictor Score
variable {M : AddSubgroup (Form (Cell s))} {N : (Cell t → Z) → AddSubgroup (Form (Cell t))}
    {e e' : Move s t}

def Moves (G : Finset (Cell t → Z)) (F : Cell s → Z)
    (M : AddSubgroup (Form (Cell s))) (N : (Cell t → Z) → AddSubgroup (Form (Cell t))) :=
  ∀ y e, rel G F y e → Reindex.Aligned e.act M (N y)

theorem moves (h : Moves G F M N) (b : Fintype.card M ≤ 2^k)
    {B : Form (Cell s)} (m : B ∈ M) :
    Narrow (rel G F) k (fun e => Assembly.castForm e.act B) := by
  intro y
  by_cases z : ∃ e, rel G F y e
  · obtain ⟨e,u⟩ := z
    have v : Fintype.card (N y) ≤ 2^k :=
      (Fintype.card_congr (h y e u).maps).le.trans b
    refine ⟨univ.image (fun x : N y => x.val),card_image_le.trans (by simpa using v),
      fun t w => ?_⟩
    exact mem_image.mpr ⟨⟨_,((h y t w).reverse _).mpr m⟩,mem_univ _,rfl⟩
  exact ⟨∅,Nat.zero_le _,fun e j => (z ⟨e,j⟩).elim⟩

def Fixed (G : Finset (Cell t → Z)) (F : Cell s → Z) (e₀ : Move s t) (k : ℕ)
    (K : Key s Z) :=
  ∀ y e e', rel G F y e → rel G F y e' → Same G F e₀ k e e' → K.push e = K.push e'

theorem same_key {L : Key s Z}
    (z : ∀ i, L.q i ∘ e.act.symm = L.q i ∘ e'.act.symm) :
    L.push e = L.push e' := by
  unfold Key.push
  congr 1
  exact funext z

theorem restored {Z' : Type c} (K : Key s Z') (d : Z' → Z)
    (z : ∀ i, K.q i ∘ e.act.symm = K.q i ∘ e'.act.symm) :
    ((⟨K.m,K.positive,K.k,K.q,K.linear,d ∘ K.lookup⟩ : Key s Z).push e) =
      ((⟨K.m,K.positive,K.k,K.q,K.linear,d ∘ K.lookup⟩ : Key s Z).push e') :=
  same_key z

end QIso.Shared

