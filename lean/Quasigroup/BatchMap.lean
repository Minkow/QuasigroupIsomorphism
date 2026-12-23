import Quasigroup.Closure

/-! Local point maps are allowed to extend separately on each row.
At the final stage a fixed bijection has already been given on every
batch. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

abbrev Batch (l : α → ι) (i : ι) := { x : α // l x = i }

def assemble {l : α → ι} {r : β → κ} (p : ι ≃ κ)
    (maps : ∀ i, Batch l i ≃ Batch r (p i)) : α ≃ β :=
  ((Equiv.sigmaFiberEquiv l).symm.trans (Equiv.sigmaCongr p maps)).trans (Equiv.sigmaFiberEquiv r)

theorem assembled {l : α → ι} {r : β → κ} (p : ι ≃ κ)
    (maps : ∀ i, Batch l i ≃ Batch r (p i)) (x : α) :
    assemble p maps x = (maps (l x) ⟨x,rfl⟩).val := rfl

theorem assembled_name {l : α → ι} {r : β → κ} (p : ι ≃ κ)
    (maps : ∀ i, Batch l i ≃ Batch r (p i)) (x : α) : r (assemble p maps x) = p (l x) :=
  (maps (l x) ⟨x,rfl⟩).property

theorem splits {l : α → ι} {r : β → κ} {p : ι ≃ κ} {e : α ≃ β}
    (names : ∀ x, r (e x) = p (l x)) : ∃ maps : ∀ i, Batch l i ≃ Batch r (p i),
      assemble p maps = e := by
  let maps (i : ι) : Batch l i ≃ Batch r (p i) :=
    e.subtypeEquiv (fun x => by rw [names,p.injective.eq_iff])
  exact ⟨maps,by ext; rfl⟩

def scope (S : Set α) (l : α → ι) (J : Finset ι) : Set α :=
  {x | x ∈ S ∨ l x ∈ J}

theorem in_scope {S : Set α} {l : α → ι} {J : Finset ι} {x : α} :
    x ∈ scope S l J ↔ x ∈ S ∨ l x ∈ J := Iff.rfl

theorem scope_mono {S : Set α} {l : α → ι} {J K : Finset ι} (le : J ⊆ K) :
    scope S l J ⊆ scope S l K :=
  fun _ h => Or.imp_right (@le _) h

/-- An actual extension on the generated row. Values outside the row
are immaterial. -/
structure RowMap (P : Table α) (Q : Table β) (X : Set α) (Y : Set β) (f : α → β) : Prop where
  bij : Set.BijOn f (P.gen X) (Q.gen Y)
  prod : ∀ x ∈ P.gen X, ∀ y ∈ P.gen X, f (P.mul x y) = Q.mul (f x) (f y)

theorem global_row {e : α ≃ β} (h : P.Iso Q e) (X : Set α) :
    RowMap P Q X (e '' X) e :=
  ⟨by rw [← P.gen_map Q h]; exact e.bijOn_image,fun a _ b _ => h a b⟩

theorem forced {X : Set α} {Y : Set β} {f g : α → β}
    (hf : RowMap P Q X Y f) (hg : RowMap P Q X Y g) {A : Set α}
    (inside : A ⊆ X) (h : Set.EqOn f g A) : Set.EqOn f g (P.gen A) := by
  let B := {x | x ∈ P.gen X ∧ f x = g x}
  have closed : P.Closed B := by
    intro x y hx hy
    exact ⟨P.gen_closed _ hx.1 hy.1,
      by rw [hf.prod x hx.1 y hy.1,hg.prod x hx.1 y hy.1,hx.2,hy.2]⟩
  exact fun _ hx => (P.gen_le closed (fun a ha => ⟨P.seed _ (inside ha),h ha⟩) hx).2

end QIso.Glue
