import Supplement.LinearModel.Faithful

/-!
# Recognition of the full natural action

Density makes the nonzero image of the intertwiner all of V.
Faithfulness of the natural action then shows that the covering
map, after the choice of orientation, is itself an isomorphism.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
attribute [local instance] BlockTest.Standard.naturalAction
variable {D : Type u} [Field D] [Module D V] {ρ : G →* AddAut V}
  {π : SpecialLinearGroup N K →* G}

theorem build [Nontrivial G] (faith : Function.Injective ρ) (d : Dense ρ D)
    (onto : Function.Surjective π) (h : 5 ≤ Fintype.card N)
    (z : ParallelZero (op (ρ.comp π))) (m : Forward (op (ρ.comp π))) :
    ∃ F : (N → K) ≃+ V, ∀ g w, F (g • w) = ρ (π g) (F w) := by
  obtain ⟨i,v,n,x⟩ := m.column z
  obtain ⟨j,ji,_,_,_⟩ := Coefficient.pick4 h i i i i
  let L := Column.pack z v ji
  have eq (g : SpecialLinearGroup N K) (w : N → K) : L (g • w) = ρ (π g) (L w) :=
    x.intertwine z h ji g w
  have nz := pack_nonzero faith d onto z n x ji
  have inj : Function.Injective L := injection h (x.intertwine z h ji) nz
  have stable (g : G) (y : V) (u : y ∈ L.range) : ρ g y ∈ L.range := by
    obtain ⟨t,rfl⟩ := onto g
    obtain ⟨w,rfl⟩ := u
    exact ⟨t • w,eq _ _⟩
  obtain ⟨w,u⟩ := nz
  have sur : Function.Surjective L := d.spans L.range stable ⟨w,rfl⟩ u
  exact ⟨AddEquiv.ofBijective L ⟨inj,sur⟩,eq⟩

theorem faithful {F : (N → K) ≃+ V} (eq : ∀ g w, F (g • w) = ρ (π g) (F w)) :
    Function.Injective π := by
  intro g t e
  apply Special.columns
  intro i
  apply F.injective
  rw [eq,eq,e]

variable [Finite V] [Nontrivial V] [Finite K] [Finite D] [Nontrivial G]

theorem natural (p : ℕ) [Fact p.Prime] [CharP D p] (faith : Function.Injective ρ)
    (d : Dense ρ D) (onto : Function.Surjective π) (h : 5 ≤ Fintype.card N)
    (dim : 35 < Module.finrank D V) (big : Nat.card V ^ 19 < Nat.card G) :
    ∃ (e : SpecialLinearGroup N K ≃* G) (F : (N → K) ≃+ V),
      ∀ g w, F (g • w) = ρ (e g) (F w) := by
  letI := char_ops (V := V) p D
  haveI : Module.Finite D V := Module.Finite.of_finite
  have hd : 2 ^ 36 ≤ Nat.card V := by
    rw [Module.natCard_eq_pow_finrank (K := D)]
    exact (Nat.pow_le_pow_left Finite.one_lt_card _).trans
      (Nat.pow_le_pow_right Nat.card_pos dim)
  have r := proper faith onto
  obtain ⟨_,z⟩ := vanish p h r hd (big.trans_le (order onto))
  obtain ⟨θ,t,v,u⟩ := orient h r z
  obtain ⟨F,a⟩ := build faith d (π := π.comp θ) (onto.comp t) h v u
  exact ⟨MulEquiv.ofBijective (π.comp θ) ⟨faithful a,onto.comp t⟩,F,a⟩

end QIso.Supplement.LinearModel
