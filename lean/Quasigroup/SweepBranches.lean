import Quasigroup.SweepUnion

/-! Generate a complete partial coset for each fresh root image. Bijectivity on the old table leaves exactly the complementary point set as a candidate list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
namespace Problem
variable (o : Sheet H K) (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S)
  (K' : Stage Q) (a : Ink α)

variable (hx : x ∉ H.S)

def trial (y : {y // y ∉ K.S}) :=
  ((Run.fromSheet o).attach hx y.property).complete u a K'

theorem trial_iff (y : {y // y ∉ K.S}) (f : Perm α) :
    Has (trial o x u K' a hx y) f ↔
      f ∈ (extending o (inc x u) K' a).target.accepts ∧ f x = y.val := by
  rw [trial,Run.complete_iff,Run.attach_iff,Run.fromSheet_iff,shape]
  change (((_ ∧ _) ∧ _) ∧ _) ↔ ((_ ∧ Rows H' K' a f) ∧ _) ∧ _
  exact ⟨fun ⟨⟨⟨m,e⟩,r⟩,h⟩ => ⟨⟨⟨m,r⟩,h⟩,e⟩,
    fun ⟨⟨⟨m,r⟩,h⟩,e⟩ => ⟨⟨⟨m,e⟩,r⟩,h⟩⟩

def fresh := Records.join (univ.toList.map (trial o x u K' a hx))

theorem fresh_exact : (extending o (inc x u) K' a).Exact (fresh o x u K' a hx) := by
  apply union _ (trial o x u K' a hx)
  intro f
  constructor
  · intro h
    have i : f x ∉ K.S := mt ((o.check _ h.1.1).carries x).mpr hx
    exact ⟨⟨_,i⟩,(trial_iff o x u K' a hx _ f).mpr ⟨h,rfl⟩⟩
  rintro ⟨y,h⟩
  exact ((trial_iff o x u K' a hx y f).mp h).1

end Problem

end QIso.Sweep

