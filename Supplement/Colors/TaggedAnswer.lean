import Supplement.Colors.TaggedQuery

/-!
# Combining all choices of roles and origins
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors.Tagged
open Equiv Short Schreier Glue Follow KnownBoard Latin Miller
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} {X : Type} [Fintype X] [MulAction (Perm (Point (Fin n))) X]
  {Z : Type v} (law : Laws.{0} c) (w : FibreScale.Ready n c ε) (P Q : Table (Fin n))
  (a : Fin n × Fin n) (m : Mode) (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def children := (m.menu (standard n)).map (send law w P Q a f h cap)

def raw := Records.join (children law w P Q a m f h cap)

def answer := Sims.Cache.finish (Mode.tagged n) (raw law w P Q a m f h cap)

theorem raw_exact :
    (restrict (m.goal P Q) f h).Matches (raw law w P Q a m f h cap) := by
  apply (Records.matches_iff _ _).mpr
  apply Records.union_correct
  intro g
  change m.Rel P Q g ∧ Preserves f h g ↔ _
  let d := standard n
  constructor
  · rintro ⟨⟨σ,u,p,v,rfl⟩,col⟩
    have t := (parastrophe d P Q σ p).mp v
    obtain ⟨i,j⟩ := recover d P (rotate d Q σ) a p t
    let e : Entry (Fin n) := (σ,land a p)
    have eq := congrArg (act σ) j
    refine ⟨_,List.mem_map_of_mem (f := send law w P Q a f h cap) ((m.mem_menu d e).mpr u),
      (send_iff law w P Q a f h cap e _).mpr ⟨p 2,⟨i,?_⟩,eq⟩⟩
    exact eq.symm ▸ col
  rintro ⟨s,v,t⟩
  obtain ⟨e,j,rfl⟩ := List.mem_map.mp v
  obtain ⟨y,⟨u,col⟩,rfl⟩ := (send_iff law w P Q a f h cap e g).mp t
  exact ⟨⟨e.1,(m.mem_menu d e).mp j,_,(parastrophe d P Q e.1 _).mpr
    (extends_iso d P (rotate d Q e.1) a e.2 y u).1,rfl⟩,col⟩

theorem exact_answer :
    (restrict (m.goal P Q) f h).Matches (answer law w P Q a m f h cap) :=
  compressed _ (raw_exact law w P Q a m f h cap)

theorem negative : answer law w P Q a m f h cap = none ↔
    ¬ ∃ σ, m.accepts σ ∧ ∃ p, Valid P Q σ p ∧ Preserves f h (act σ p) := by
  rw [rejects (exact_answer law w P Q a m f h cap)]
  apply not_congr
  change (∃ g, m.Rel P Q g ∧ Preserves f h g) ↔ _
  constructor
  · rintro ⟨_,⟨σ,u,p,v,rfl⟩,col⟩
    exact ⟨σ,u,p,v,col⟩
  rintro ⟨σ,u,p,v,col⟩
  exact ⟨_,⟨σ,u,p,v,rfl⟩,col⟩

theorem check_iff (g : Perm (Point (Fin n))) :
    Mode.check (answer law w P Q a m f h cap) g = true ↔ m.Rel P Q g ∧ Preserves f h g := by
  rw [Mode.check,Sims.Cache.accepts_iff]
  exact ((Records.matches_iff _ _).mp (exact_answer law w P Q a m f h cap) g).symm

theorem short {r : Perm (Point (Fin n))} {L : List (Perm (Point (Fin n)))}
    (out : answer law w P Q a m f h cap = some (r,L)) :
    (m.Rel P Q r ∧ Preserves f h r) ∧
    groupOf L = m.aut P ⊓ stabilizer (Perm (Point (Fin n))) f ∧ L.length ≤ Mode.finalLimit n := by
  have ok := exact_answer law w P Q a m f h cap
  rw [out] at ok
  have sm := compression_size (Mode.tagged n) out
  have sub : groupOf L ≤ m.aut P := ok.2.le.trans inf_le_left
  have le := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective sub)
  have sz := m.log_card (standard n) P a ((Fintype.card_fin n).le.trans Nat.lt_log2_self.le)
  exact ⟨ok.1,ok.2,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (sm.trans (le.trans sz))⟩

end QIso.Supplement.Colors.Tagged
