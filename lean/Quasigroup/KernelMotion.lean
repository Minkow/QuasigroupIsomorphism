import Quasigroup.KernelSum

/-! The action permutes the minimal kernels. Every endomorphism
commuting with the ring preserves each individual kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {D : Subring (End M)} {U V : AddSubgroup M} {f : End M}

def Normalizes (ρ : Rep G M) (D : Subring (End M)) :=
  ∀ g : G, ∀ f ∈ D, act (adj ρ) g f ∈ D

def move (ρ : Rep G M) (g : G) (U : AddSubgroup M) := U.map (act ρ g)

theorem move_one (ρ : Rep G M) (U : AddSubgroup M) : move ρ 1 U = U := by
  rw [move,map_one]
  exact U.map_id

theorem move_mul (ρ : Rep G M) (g h : G) (U : AddSubgroup M) :
    move ρ (g*h) U = move ρ g (move ρ h U) := by
  rw [move,move,move,map_mul,AddSubgroup.map_map]
  rfl

theorem moved (ρ : Rep G M) (g : G) {x : M} (m : x ∈ U) :
    act ρ g x ∈ move ρ g U := ⟨x,m,rfl⟩

theorem undo (ρ : Rep G M) (g : G) (x : M) : act ρ g⁻¹ (act ρ g x) = x := by
  rw [←act_mul,inv_mul_cancel,map_one]; rfl

theorem in_move (ρ : Rep G M) (g : G) (x : M) :
    x ∈ move ρ g U ↔ act ρ g⁻¹ x ∈ U := by
  constructor
  · rintro ⟨v,m,rfl⟩
    rwa [undo]
  exact fun h => ⟨_,h,act_cancel ..⟩

theorem slide (ρ : Rep G M) (g : G) (f : End M) (x : M) :
    act (adj ρ) g f (act ρ g x) = act ρ g (f x) := by
  change act ρ g (f (act ρ g⁻¹ (act ρ g x))) = _
  rw [undo]

theorem Atom.move (a : Atom D U) (ok : Normalizes ρ D) (g : G) :
    Atom D (Linear.move ρ g U) where
  closed x h := by
    apply (in_move ..).mpr
    apply a.closed
    intro y m z
    have t : KillsOn (act (adj ρ) g y) (Linear.move ρ g U) := by
      rintro _ ⟨v,mv,rfl⟩
      rw [slide,z v mv,map_zero]
    have e := h _ (ok g y m) t
    change act ρ g (y (act ρ g⁻¹ x)) = 0 at e
    simpa only [undo,map_zero] using congrArg (act ρ g⁻¹) e
  pos e := by
    apply a.pos
    apply bot_unique
    intro x m
    have t := moved ρ g m
    rw [e,AddSubgroup.mem_bot] at t
    exact AddSubgroup.mem_bot.mpr (by simpa only [undo,map_zero] using congrArg (act ρ g⁻¹) t)
  strict e := by
    apply a.strict
    apply top_unique
    intro x _
    have h : act ρ g x ∈ Linear.move ρ g U := by rw [e]; trivial
    rwa [in_move,undo] at h
  minimal f m x t n z := by
    have a' := a.minimal _ (ok g⁻¹ f m) _ ((in_move ..).mp t)
      (fun e => n (by simpa only [act_cancel,map_zero] using congrArg (act ρ g) e))
      (by rw [slide,z,map_zero])
    rintro _ ⟨v,mv,rfl⟩
    have eq := a' v mv
    rw [conjugate,inv_inv] at eq
    change act ρ g⁻¹ (f (act ρ g v)) = 0 at eq
    simpa only [act_cancel,map_zero] using congrArg (act ρ g) eq

end QIso.Soluble.Linear
