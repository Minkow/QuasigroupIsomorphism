import Quasigroup.CacheSelect
import Quasigroup.PackedPerm

/-! The original generators retain their representation. Products inside the sifting table are stored as pairs of vectors of length n. -/
set_option autoImplicit false
namespace QIso.Sims.Cache
open Short Schreier Equiv
universe u v
variable {α : Type u} {n : ℕ} (e : α ≃ Fin n)

def encode : Perm α ≃* Packed n := e.permCongrHom.trans (Packed.toPerm n).symm

def finish (s : State (Perm α)) : State (Perm α) :=
  compact (List.finRange n) n (encode e).toMonoidHom s

theorem finish_eq [DecidableEq α] [Finite α] {U : List α} (all : ∀ x, x ∈ U)
    (s : State (Perm α)) :
    finish e s = Soluble.shrink (member U U.length) s :=
  compact_eq (Nat.card_fin n).le Packed.base (encode e).injective (faithful all) s

def accepts (s : State (Perm α)) (g : Perm α) : Bool :=
  match s with
  | none => false
  | some (r,L) =>
    let f := (encode e).toMonoidHom
    member (List.finRange n) n (f (r⁻¹*g)) (L.map f)

theorem accepts_iff (s : State (Perm α)) (g : Perm α) :
    accepts e s g = true ↔ (reply s).denotes g := by
  cases s with
  | none => simp [accepts,reply,Glue.Reply.denotes]
  | some t =>
    let f := (encode e).toMonoidHom
    change member (List.finRange n) n (f (t.1⁻¹*g)) (t.2.map f) = true ↔ t.1⁻¹*g ∈ groupOf t.2
    rw [Packed.check,project,Subgroup.mem_map]
    exact ⟨fun ⟨_,u,w⟩ => (encode e).injective w ▸ u,fun h => ⟨_,h,rfl⟩⟩

end QIso.Sims.Cache

