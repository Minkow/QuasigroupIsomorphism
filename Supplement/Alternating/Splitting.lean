import Supplement.Alternating.ShortLifts

/-!
# A central cover splits in the large-order range

The relation between short representatives is stable under
multiplication by inserting a representative at the intermediate
placement. At the base placement the entire kernel consequently lies
in a single faithful local subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating.Block
open Equiv Finset Subgroup
universe v
variable {G I D V : Type v} [Group G] [Fintype I] [Field D] [AddCommGroup V] [Module D V]
  {σ : G →* Perm I} {ρ : G →* AddAut V} {S : Finset I} {a b x y : G} {B : Block σ D}

theorem Transfers.mul (u : B.Transfers x) (w : B.Transfers y) (h : Cover σ)
    (large : 84 ≤ Fintype.card I) : B.Transfers (x*y) := by
  intro a b sa sb fix
  obtain ⟨t,st,ft⟩ := B.representative h large (y*a)
  rw [←mul_assoc] at ft
  have e : b⁻¹*(x*y)*a = (b⁻¹*x*t)*(t⁻¹*y*a) := by group
  rw [e] at fix ⊢
  have f : B.Fixes (b⁻¹*x*t) := by
    intro i m
    have r := fix i m
    rwa [map_mul,Perm.mul_apply,ft i m] at r
  exact (B.onSet _).mul_mem (u _ _ st sb f) (w _ _ sa st ft)

theorem Transfers.inv (u : B.Transfers x) : B.Transfers x⁻¹ := by
  intro a b sa sb fix
  have e : b⁻¹*x⁻¹*a = (a⁻¹*x*b)⁻¹ := by group
  rw [e] at fix ⊢
  apply (B.onSet _).inv_mem
  apply u _ _ sb sa
  intro i m
  have s := fix i m
  rw [map_inv] at s
  exact (congrArg (σ (a⁻¹*x*b)) s.symm).trans (Perm.apply_inv_self _ _)

theorem Apart.transfers (s : B.Apart ρ) (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (q : Moving.Quasi G) (faith : Function.Injective ρ) (d : Dense ρ D) (x : G) :
    B.Transfers x := by
  have m : x ∈ Subgroup.closure (B.gens univ) :=
    show x ∈ B.onSet univ by rw [B.all h large q]; trivial
  induction m using Subgroup.closure_induction with
  | mem _ u =>
    obtain ⟨g,_,rfl⟩ := u
    exact s.short_transfers h large faith d
      ⟨B.letters g,by rw [B.card]; omega,B.member (Finset.Subset.refl _)⟩
  | one => exact s.short_transfers h large faith d B.short_one
  | mul _ _ _ _ a b => exact a.mul b h large
  | inv _ _ a => exact a.inv

theorem Apart.injective (s : B.Apart ρ) (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (q : Moving.Quasi G) (faith : Function.Injective ρ) (d : Dense ρ D) : Function.Injective σ := by
  apply (injective_iff_map_eq_one _).mpr
  intro x e
  have m := s.transfers h large q faith d x 1 1 B.short_one B.short_one
    (fun i _ => by rw [inv_one,one_mul,mul_one,e,Perm.one_apply])
  rw [inv_one,one_mul,mul_one] at m
  exact s.local_injective h large faith d (by rw [card_compl,B.size]; omega : B.Aᶜ.card + 7 ≤ _)
    m (B.onSet _).one_mem (e.trans (map_one _).symm)

theorem local_of_support (B : Block σ D) (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (inj : Function.Injective σ) (n : 7 ≤ S.card) (m : (σ x).support ⊆ S) :
    x ∈ B.onSet S := by
  obtain ⟨y,a,e⟩ := B.full h large n m
  exact inj e ▸ a

end QIso.Supplement.Alternating.Block
