import Quasigroup.RowCoset

/-! Row comparisons with colors. Witnesses are defined on generated
sets and only have to agree with the candidate on the seed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Test
open Equiv
universe u v w t s
variable {α : Type u} {β : Type v} {γ : Type w} {σ : Type t} {τ : Type s}
    {P : Table α} {Q : Table β} {R : Table γ} {arity : σ → ℕ}
    {c : Paint α arity τ} {d : Paint β arity τ} {b : Paint γ arity τ}
    {e : α ≃ β} {g : β ≃ γ} {X : Set α}

theorem localize (h : Global P Q c d e) (X : Set α) : Test P Q c d e X :=
  ⟨e,global_row h.1 _,Set.eqOn_refl _ _,fun i x _ => h.2 i x (fun _ => trivial)⟩

theorem congr {f : α ≃ β} (h : Test P Q c d e X) (eq : Set.EqOn e f X) :
    Test P Q c d f X := by
  obtain ⟨t,ht,et,colors⟩ := h
  have im : e '' X = f '' X := Set.image_congr (fun _ hx => eq hx)
  rw [im] at ht
  exact ⟨t,ht,fun x hx => (et hx).trans (eq hx),colors⟩

theorem trans (h : Test P Q c d e X) (k : Test Q R d b g (e '' X)) :
    Test P R c b (e.trans g) X := by
  obtain ⟨f,t,ag,c1⟩ := h
  obtain ⟨l,u,al,c2⟩ := k
  have comp := u.bij.comp t.bij
  rw [Set.image_image] at comp
  refine ⟨l ∘ f,⟨comp,?_⟩,?_,?_⟩
  · intro x hx y hy
    exact (congrArg l (t.prod _ hx _ hy)).trans
      (u.prod _ (t.bij.mapsTo hx) _ (t.bij.mapsTo hy))
  · intro x hx
    exact (congrArg l (ag hx)).trans (al (Set.mem_image_of_mem _ hx))
  intro i z hz
  exact (c1 i z hz).trans (c2 i (f ∘ z) (fun j => t.bij.mapsTo (hz j)))

theorem symm [Nonempty α] (h : Test P Q c d e X) :
    Test Q P d c e.symm (e '' X) := by
  obtain ⟨f,t,ag,col⟩ := h
  let l := Function.invFunOn f (P.gen X)
  have il : Set.InvOn l f (P.gen X) (Q.gen (e '' X)) := t.bij.invOn_invFunOn
  have rev := t.bij.symm il.symm
  refine ⟨l,⟨by rw [e.symm_image_image]; exact rev,?_⟩,?_,?_⟩
  · intro x hx y hy
    have eq : f (P.mul (l x) (l y)) = Q.mul x y := by
      rw [t.prod _ (rev.mapsTo hx) _ (rev.mapsTo hy),il.2 hx,il.2 hy]
    rw [← eq]
    exact il.1 (P.gen_closed _ (rev.mapsTo hx) (rev.mapsTo hy))
  · rintro _ ⟨x,hx,rfl⟩
    rw [e.symm_apply_apply,← ag hx]
    exact il.1 (P.seed _ hx)
  intro i z hz
  have eq : f ∘ (l ∘ z) = z := funext fun j => il.2 (hz j)
  exact (congrArg (d i) eq.symm).trans (col i _ (fun j => rev.mapsTo (hz j))).symm

end QIso.Glue.Test
