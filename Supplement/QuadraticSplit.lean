import Supplement.HyperbolicCoordinates
import Quasigroup.WittObstruction

/-!
# Splitting a marked quadratic space

When a hyperbolic plane is removed, the new space is split exactly
when the old one was. This uses totally singular subspaces, including
in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Quadratic
open Module Sesqui Polar
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

def data (m : O.marked = true) : QuadraticData O.B O.q :=
  ⟨fun a => by rw [O.twist,(O.extra m).1.identity],(O.extra m).2.1,(O.extra m).2.2⟩

theorem zero (m : O.marked = true) : O.q 0 = 0 := by
  simpa using (data m).homogeneous 0 0

theorem room_le [Finite V] {n : ℕ} (r : Room O n) : 2 * n ≤ finrank K V := by
  induction n generalizing V with
  | zero => simp
  | succ n ih =>
    letI : FiniteDimensional K V := Module.Finite.of_finite
    obtain ⟨P⟩ := r.pair
    have h := ih (P.room r)
    rw [P.rank]
    omega

theorem split_room [Finite V] (m : O.marked = true) {n : ℕ} (dim : finrank K V = 2*n) :
    Split K O.q ↔ Room O n := by
  constructor
  · rintro ⟨U,h,t⟩
    refine ⟨U,by omega,fun x hx y hy => ?_,t⟩
    have e := (data m).polar x y
    rw [t _ (U.add_mem hx hy),t x hx,t y hy,zero_add,zero_add] at e
    exact e.symm
  intro r
  obtain ⟨U,h,s,t⟩ := r
  have u := room_le (O := O) (n := finrank K U) ⟨U,le_rfl,s,t⟩
  exact ⟨U,by omega,t⟩

def extend (P : Pair O) (U : Submodule K P.part.rest) :
    K × U →ₗ[K] V where
  toFun a := P.part.split ((a.1,0),a.2.val)
  map_add' a b := by rw [←map_add]; simp
  map_smul' t a := by rw [RingHom.id_apply,←map_smul]; simp

theorem extend_inj (P : Pair O) (U : Submodule K P.part.rest) :
    Function.Injective (extend P U) := by
  intro a b h
  have e : ((a.1,(0 : K)),a.2.val) = ((b.1,0),b.2.val) := P.part.split.injective h
  simp only [Prod.mk.injEq] at e
  exact Prod.ext e.1.1 (Subtype.ext e.2)

theorem split_rest [Finite V] (P : Pair O) (m : O.marked = true) :
    Split K P.residual.q ↔ Split K O.q := by
  have d := P.rank
  letI : FiniteDimensional K V := Module.Finite.of_finite
  constructor
  · rintro ⟨U,h,t⟩
    refine ⟨LinearMap.range (extend P U),?_,?_⟩
    · rw [LinearMap.finrank_range_of_inj (extend_inj P U),finrank_prod,finrank_self]
      omega
    rintro _ ⟨x,rfl⟩
    change O.q (P.part.split ((x.1,0),x.2.val)) = _
    rw [P.split_q m,t _ x.2.property,mul_zero,add_zero]
  intro h
  obtain ⟨U,u,t⟩ := h
  have r := (split_room m (n := (finrank K U-1)+1) (by omega)).mp ⟨U,u,t⟩
  exact (split_room (O := P.residual) m (n := finrank K U-1) (by omega)).mpr (P.room r)

def Anisotropic (O : Model K V) : Prop := ∀ x, x ≠ 0 → O.q x ≠ 0

theorem of_singular (m : O.marked = true) (h : ¬ Anisotropic O) :
    Nonempty (Pair O) := by
  unfold Anisotropic at h
  push_neg at h
  obtain ⟨x,hx,q⟩ := h
  have b : O.B x x = 0 := by rw [O.self m,q,mul_zero]
  obtain ⟨y,t⟩ := O.unit hx
  obtain ⟨_,a,v,w⟩ := O.adjust b q t
  exact ⟨⟨x,_,b,v,a,q,w⟩⟩

theorem at_two [Finite V] (m : O.marked = true) (d : finrank K V = 2) :
    Split K O.q ↔ ¬ Anisotropic O := by
  constructor
  · rintro ⟨U,t,q⟩ a
    letI : FiniteDimensional K U := Module.Finite.of_finite
    letI : Nontrivial U := finrank_pos_iff.mp (show 0 < finrank K U by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : U)
    exact a x (fun h => nx (Subtype.ext h)) (q x x.property)
  intro a
  obtain ⟨P⟩ := of_singular m a
  apply (split_rest P m).mp
  have b := P.rank
  refine ⟨⊥,by rw [finrank_bot]; omega,fun x hx => ?_⟩
  change x = 0 at hx
  rw [hx,zero (O := P.residual) m]

end QIso.Supplement.Quadratic
