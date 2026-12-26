import Supplement.Abelian.Periodic

/-!
# Separating cyclic parameters by two translates

Write D(a) = U(a) - W(a). If D(a)Z and D(ga)Z agree with
D(b)Z and D(gb)Z respectively for a generator g, the two actions
agree on (U(a) - U(b))Z and hence on D(b⁻¹a)Z. Coprime torsion
then gives D(b⁻¹a)Z = 0. No division by 2 is involved.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G]
variable {T : Type w} [CommGroup T] {g a b : T}
variable {U W : T →* Ops V} {Z : Ops V}

theorem remove_square (p : ℕ) [Fact p.Prime] [CharP (Ops V) p] {n : ℕ}
    (pos : 0 < n) (cop : p.Coprime n) {s t : Ops V}
    (comm : Commute s t) (h : s ^ n = 1) (k : t ^ n = 1)
    (u : (s-t)*((s-t)*Z) = 0) : (s-t)*Z = 0 := by
  have e := sub_pow_char_pow_of_commute p n.totient comm
  rw [periodic cop h,periodic cop k] at e
  have l := Nat.one_lt_pow (Nat.totient_pos.mpr pos).ne' (Fact.out : p.Prime).one_lt
  exact AddMonoidHom.ext fun v => square l e (Z v) (DFunLike.congr_fun u v)

theorem advance (c : Commute (U g) (W g)) (gen : ∀ t, t ∈ Submonoid.powers g)
    (h : U g * Z = W g * Z) (t : T) : (U t - W t) * Z = 0 := by
  obtain ⟨n,rfl⟩ := (Submonoid.mem_powers_iff t g).mp (gen t)
  rw [map_pow,map_pow,sub_mul,sub_eq_zero]
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,(c.pow_right n).left_comm,h,←mul_assoc,←pow_succ]

theorem ratio (F : T →* Ops V) {D : Ops V} (comm : Commute D (F b⁻¹))
    (h : D * ((F a - F b) * Z) = 0) : D * ((F (b⁻¹*a)-1) * Z) = 0 := by
  have e : F (b⁻¹*a)-1 = F b⁻¹ * (F a - F b) := by
    rw [mul_sub,←map_mul,←map_mul,inv_mul_cancel,map_one]
  rw [e,mul_assoc,comm.left_comm,h,mul_zero]

theorem subtract (h : (U a - W a)*Z = (U b - W b)*Z) :
    (U a - U b)*Z = (W a - W b)*Z := by
  rw [sub_mul,sub_mul] at h ⊢
  rw [sub_eq_sub_iff_add_eq_add] at h ⊢
  exact h.trans (add_comm _ _)

theorem shifted (c : ∀ s t, Commute (U s) (W t)) (gen : ∀ t, t ∈ Submonoid.powers g)
    (e : (U a-W a)*Z = (U b-W b)*Z) (f : (U (g*a)-W (g*a))*Z = (U (g*b)-W (g*b))*Z) :
    (U (b⁻¹*a) - W (b⁻¹*a)) * ((U (b⁻¹*a) - W (b⁻¹*a))*Z) = 0 := by
  have m := subtract e
  have n := subtract f
  rw [map_mul,map_mul,map_mul,map_mul,←mul_sub,←mul_sub,mul_assoc,mul_assoc] at n
  let t := b⁻¹*a
  have l := advance (c g g) gen (n.trans (congrArg (W g * ·) m.symm)) t
  have r := advance (c g g) gen ((congrArg (U g * ·) m.symm).trans n) t
  have x := ratio U ((((Commute.all t b⁻¹).map U).sub_left (c b⁻¹ t).symm)) l
  have y := ratio W ((c t b⁻¹).sub_left ((Commute.all t b⁻¹).map W)) r
  change (U t - W t)*((U t - W t)*Z) = 0
  conv_lhs => arg 2; rw [←sub_sub_sub_cancel_right (U t) (W t) 1,sub_mul]
  rw [mul_sub,x,y,sub_zero]

end QIso.Supplement.Commuting
