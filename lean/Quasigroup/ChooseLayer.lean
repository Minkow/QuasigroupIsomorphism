import Quasigroup.AtomPrime

/-! Choosing a single prime across all slots is essential for
projection. The selector commutes with simultaneous transport of
coordinates. Zero denotes the all-socles case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup Socle Factors
universe u v w t a
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {R : Type t} {M : R → Type w} [∀ j, Group (M j)] {p : ℕ}

def available (K : I → Type v) [∀ i, Group (K i)] (p : ℕ) :=
  p.Prime ∧ ∃ i, selected p (K i) ≠ ⊥

def prime (K : I → Type v) [∀ i, Group (K i)] :=
  if h : ∃ p, available K p then Nat.find h else 0

theorem selected_prime (nz : prime K ≠ 0) : available K (prime K) := by
  unfold prime at *
  split at nz
  · rename_i h
    rw [dif_pos h]
    exact Nat.find_spec h
  exact (nz rfl).elim

theorem least (h : available K p) : prime K ≠ 0 ∧ prime K ≤ p := by
  have ex := Exists.intro _ h
  rw [prime,dif_pos ex]
  exact ⟨(Nat.find_spec ex).1.ne_zero,Nat.find_min' ex h⟩

theorem relabel (e : I ≃ R) (g : ∀ i, K i ≃* M (e i)) : prime K = prime M := by
  have iff (p) : available K p ↔ available M p := by
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨i,h⟩
      exact ⟨e i,(selected_ne p (g i)).mp h⟩
    rintro ⟨j,h⟩
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i,(selected_ne p (g i)).mpr h⟩
  by_cases hk : prime K = 0
  · by_cases hm : prime M = 0
    · exact hk.trans hm.symm
    exact ((least ((iff _).mpr (selected_prime hm))).1 hk).elim
  have a := least ((iff _).mp (selected_prime hk))
  exact le_antisymm (least ((iff _).mpr (selected_prime a.1))).2 a.2

def layer (K : I → Type v) [∀ i, Group (K i)] (i : I) := selected (prime K) (K i)

instance layer_normal (K : I → Type v) [∀ i, Group (K i)] (i : I) :
    (layer K i).Normal := selected_normal

theorem transported (e : I ≃ R) (g : ∀ i, K i ≃* M (e i)) (i : I) :
    (layer K i).map (g i).toMonoidHom = layer M (e i) := by
  rw [layer,layer,relabel e g,selected_iso]

theorem elementary (nz : prime K ≠ 0) :
    (prime K).Prime ∧ ∀ i, (∀ x ∈ layer K i, ∀ y ∈ layer K i, Commute x y) ∧
        (∀ x ∈ layer K i, x ^ prime K = 1) :=
  ⟨(selected_prime nz).1,fun _ => selected_elementary nz⟩

variable [∀ i, Finite (K i)]

theorem reduced (none : prime K = 0) (i : I) : Reduced (K i) := by
  apply no_prime
  intro p hp
  by_contra ne
  exact (least (K := K) ⟨hp,i,ne⟩).1 none

def factors (none : prime K = 0) (i : I) :
    layer K i ≃* (∀ j : Coordinate (socle (K i)), j.Factor) :=
  (MulEquiv.subgroupCongr (show layer K i = socle (K i) by rw [layer,none])).trans
    (reduced none i).product

theorem active_slot [Nontrivial (∀ i, K i)] : ∃ i, layer K i ≠ ⊥ := by
  by_cases hp : prime K = 0
  · obtain ⟨x,y,e⟩ := exists_pair_ne (∀ i, K i)
    obtain ⟨i,ne⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      exact e (funext h)
    letI : Nontrivial (K i) := ⟨x i,y i,ne⟩
    obtain ⟨A,_,h⟩ := atom_inside (A := (⊤ : Subgroup (K i))) inferInstance top_ne_bot
    exact ⟨i,fun b => h.nonzero (bot_unique ((atom_in_socle h).trans
        (le_of_eq (show socle (K i) = ⊥ by rw [layer,hp] at b; exact b))))⟩
  exact (selected_prime hp).2

end QIso.Glue.Active
