import Quasigroup.LayoutRename
import Quasigroup.ZCoordinates

/-! Naturality of the positive exit. The table isomorphism transports
individual indices, the generated subtable, all names and both tables
via one additive equivalence of the selected spaces. -/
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

def Matches (Z : Layout J B s k h vy) : Prop :=
  Z.U.other = neutral B (b h C) C ∧ Z.U.start = f.w.sub L.U.start ∧ Z.prime = L.prime ∧
  Z.U.F.K = L.U.F.K ∧ Z.U.F.M = L.U.F.M ∧ Z.U.F.l = L.U.F.l ∧
  L.extension.image f.e = Z.extension ∧
  ∃ i : ↥(L.U.D.ambient.part (2*k) L.U.start) ≃ ↥(Z.U.D.ambient.part (2*k) Z.U.start),
    (∀ x, f.w.sub (L.embedding x) = Z.embedding (i x)) ∧
    L.U.B.image i = Z.U.B ∧ L.picked.image i = Z.picked ∧
    ∃ (q : Words.Iso (L.seeds.law vy (by decide) L.fit L.hs) (Z.seeds.law vy (by decide) Z.fit Z.hs))
      (g : L.selected.V ≃+ Z.selected.V),
      Z.selected.origin = q.e L.selected.origin ∧ q.Carries L.selected.T Z.selected.T g ∧
      L.selected.labels.Preserves Z.selected.labels g.toEquiv ∧
      ∀ x a, L.selected.labels.atName (L.U.F.label x) a ↔
        Z.selected.labels.atName (Z.U.F.label (i x)) (g a)

include r settled in
theorem compatible (K : f.options L r) :
    ∃ Z : Layout J B s k h vy, f.Matches L Z := by
  let u := f.contract L.U r
  let q := f.qmap L r
  let V := f.targetScene L.U r
  have e := u.labels L.U.F V
  obtain ⟨T,v,g,a,t,m,hg⟩ := L.selected.sync K q u.e (f.dmap L r)
    u.active_eq e (u.name_map V L.seeds vy (by decide))
  refine ⟨f.layout L r settled T,rfl,rfl,rfl,rfl,rfl,rfl,?_,u.e,fun _ => rfl,rfl,t,q,g,v,a,m,?_⟩
  · exact (f.subtable L.U r L.picked).trans
      (congrArg ((f.targetRows L.U r).generated (E.inject k (f.w.sub L.U.start))) t)
  intro x b
  exact (hg _ _).trans (iff_of_eq (congrArg (fun z => T.labels.atName z (g b)) (e x)))

theorem equivariant (run : L.U.other = neutral A (b h C) C)
    (hc : 2 ≤ C) (size : 1000000*(p h C)^3 ≤ s)
    (enough : 2^60 * wordCost h C ≤ words (p h C) s) :
    ∃ Z : Layout J B s k h vy, f.Matches L Z := by
  obtain ⟨_,a,_,_⟩ := scale h C
  have cap := (FSize.large (by omega) size).2.1
  have fits : b h C+3 ≤ s := by omega
  obtain ⟨E,r,settled⟩ := f.rows k fits L.U.D
    (L.U.computed.trans (by rw [run]))
  obtain ⟨K⟩ := f.option L r settled hc size enough
  exact f.compatible L r settled K

end QIso.Geometry.Correspondence
