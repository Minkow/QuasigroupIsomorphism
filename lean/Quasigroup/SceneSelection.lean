import Quasigroup.OrbitSelection

/-! From a completed scene to the canonical table and the selected
indices. No global geometry or a priori short-sum deficit is supplied. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso
open Geometry Entropy Window Projective Finset
universe u

namespace Projective.World
variable {X : Type u} [DecidableEq X] {B : Frame X} {W : World B}

def direction (a : W.Letter) : Option X := a.val.map Sigma.fst

theorem original (W : World B) (d : X) :
    d ∈ W.O ↔ ∃ a : W.Letter, direction a = some d := by
  constructor
  · intro hd
    obtain ⟨F,h⟩ := W.covers _ hd
    obtain ⟨m,_⟩ := (F.encode_placed _).direction (F.given h)
    exact ⟨⟨some ⟨d,m⟩,hd⟩,rfl⟩
  rintro ⟨⟨_|⟨x,m⟩,h⟩,e⟩
  · cases e
  exact (Option.some.inj e : x = d) ▸ h

end Projective.World
namespace Geometry.Rank.Scene.Seeds
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n C s b E m : ℕ}
    {D : R.Scene h r n} (A : D.Seeds) (vy : VeblenYoung.{u}) (wide : 10 ≤ r)
    (supply : 400*s+10 ≤ n) (hs : 2 ≤ s)

def rayName (a : (A.world vy wide).Letter) : Option (Set (R.Code h r)) :=
  (World.direction a).map Dot.val

theorem occurs (d : Set (R.Code h r)) :
    d ∈ D.originalsSet ↔ ∃ a, A.rayName vy wide a = some d := by
  rw [← D.roots_image]
  constructor
  · intro hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    obtain ⟨a,e⟩ := ((A.world vy wide).original x).mp hx
    exact ⟨a,by rw [rayName,e]; rfl⟩
  rintro ⟨a,e⟩
  unfold rayName at e
  obtain ⟨x,h,rfl⟩ := Option.map_eq_some_iff.mp e
  exact mem_image_of_mem _ (((A.world vy wide).original x).mpr ⟨a,h⟩)

theorem seen (x : X) (hx : x ∈ R.active) : ∃ a, A.rayName vy wide a = some (D.label x) :=
  (A.occurs vy wide _).mp (mem_image_of_mem _ hx)

abbrev law := Atlas.rules (A.room vy wide supply) hs

def alphabet {p : ℕ} (hp : p.Prime) (dvd : p ∣ A.frame.q) : Words.Alphabet (A.law vy wide supply hs) p :=
  Atlas.alphabet (A.room vy wide supply) hs ((A.world vy wide).axes hp dvd)

theorem deficit (hc : 2 ≤ C) (low : m ≤ 2*C^2*(D.originalsSet.card*C^(b+2)))
    (high : D.pairSet.card ≤ m*C^E) :
    (A.law vy wide supply hs).gap ≤
      1 + ((b+4+E:ℕ):ℝ)*Real.logb 2 (C:ℝ) := by
  let W := A.world vy wide
  obtain ⟨p,hp,dvd⟩ := W.prime_exists
  have h := Estimates.doubling hc low high (A.alphabet_size vy wide) (A.sums vy wide)
  have pos : 0 < Nat.card (Set.range (World.code (W := W))) := Nat.card_pos
  have e := Estimates.log_times (by omega) pos h
  rw [law,Atlas.gap_label _ _ (W.axes hp dvd) World.code World.code_eq,logValues]
  exact sub_le_iff_le_add.mpr e

theorem select {p : ℕ} (hp : p.Prime) (dvd : p ∣ A.frame.q) (hc : 2 ≤ C)
    (hm : 0 < m) (live : m ≤ 2*C^2*R.active.card)
    (fit : 4*h+4 ≤ n) (line : D.l+2 < C^3) (upper : D.originalsSet.card ≤ m)
    (length : 2^60 * budget p (A.law vy wide supply hs).gap ≤ s) :
    Nonempty (Words.Selection (A.alphabet vy wide supply hs hp dvd)
      (A.rayName vy wide) R.active D.label m C) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact Words.Selection.choose_origin _ hc hm live
    (Estimates.letters_above hm (A.order_bound vy wide fit line) upper (A.alphabet_size vy wide))
    (A.seen vy wide) length

end Geometry.Rank.Scene.Seeds
end QIso
