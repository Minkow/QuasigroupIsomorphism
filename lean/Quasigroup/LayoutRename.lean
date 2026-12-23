import Quasigroup.CompletionRename
import Quasigroup.OriginChange

/-! Use the transferred parameters and an arbitrary optimizer table
on the target side. The characteristic can be kept unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Correspondence
open Finset Probe Rank FSize
universe u v w
variable {α : Type u} {β : Type v} {Ω Γ : Type w}
    [Fintype α] [Fintype β] [DecidableEq Ω] [DecidableEq Γ] [Fintype Ω] [Fintype Γ]
    {P : Table α} {Q : Table β} {C M s k h : ℕ}
    {A : Finset Ω} {B : Finset Γ} {G : OrbitData P Ω C M} {J : OrbitData Q Γ C M}
    (f : Correspondence G J A B)

open Entropy Window
variable {vy : VeblenYoung.{w}} (L : Layout G A s k h vy) {E : Stable B s}
    (r : f.w.Related L.U.D.F E.F)
    (settled : E.F = finalRows B k (b h C) C s J.root J.third (neutral B (b h C) C))

abbrev newSeeds := (f.contract L.U r).seeds (f.targetScene L.U r) L.seeds
abbrev newLaw := (f.newSeeds L r).law vy (by decide) L.fit L.hs
abbrev newName := (f.newSeeds L r).rayName vy (by decide)
abbrev qmap := (f.contract L.U r).rules (f.targetScene L.U r) L.seeds vy (by decide) L.fit L.hs
abbrev dmap := ((f.contract L.U r).jointMap L.U.F (f.targetScene L.U r)).sets

theorem characteristic : L.prime ∣ (f.newSeeds L r).frame.q :=
  (f.contract L.U r).character (f.targetScene L.U r) L.seeds vy (by decide) L.dvd

theorem order : (f.newSeeds L r).frame.q < 2*C^3 :=
  (((f.contract L.U r).change (f.targetScene L.U r) L.seeds vy (by decide)).order).symm.trans_lt
    L.order

theorem gap : (f.newLaw L r).gap ≤ gapCap h C :=
  ((f.qmap L r).gap L.hs).symm.trans_le L.gap

abbrev newAlphabet := (f.newSeeds L r).alphabet vy (by decide) L.fit L.hs L.hp (f.characteristic L r)

abbrev options := Words.Selection (f.newAlphabet L r) (f.newName L r)
    ((E.onPart (E.inject k (f.w.sub L.U.start))).cut
      (L.U.B.image (f.component L.U r).e)).active (f.targetScene L.U r).label B.card C

def layout (settled : E.F = finalRows B k (b h C) C s J.root J.third (neutral B (b h C) C))
    (T : f.options L r) : Layout J B s k h vy :=
  ⟨f.completion L.U r settled,f.newSeeds L r,L.fit,L.hs,L.prime,L.hp,
    f.characteristic L r,f.order L r,f.gap L r,T⟩

include settled in
theorem option (hc : 2 ≤ C) (size : 1000000*(p h C)^3 ≤ s)
    (enough : 2^60 * wordCost h C ≤ words (p h C) s) : Nonempty (f.options L r) := by
  let U := f.completion L.U r settled
  have hm := card_pos.mpr (show B.Nonempty from ⟨_,U.start.property⟩)
  have hb : L.prime ≤ 2*C^3 :=
    (Nat.le_of_dvd (Nat.zero_lt_of_lt (L.seeds.world vy (by decide)).order) L.dvd).trans L.order.le
  have a := budget_mono L.hp.pos hb (f.gap L r)
  exact (f.newSeeds L r).select vy (by decide) L.fit L.hs L.hp (f.characteristic L r)
    hc hm U.live (ready size).2.2 U.line U.direction_count.2
    ((Nat.mul_le_mul_left (2^60) a).trans enough)

end QIso.Geometry.Correspondence
