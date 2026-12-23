import Quasigroup.AxisLetterThrough

/-! A matching lift belongs to the join of the matching slices. Only that join needs primary projection kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLetter
open SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 15600
set_option synthInstance.maxHeartbeats 250000


open Matrix AxisFrame AxisPlace
variable {n : ℕ} (v : Fin 2 ↪ Fin n) (many : ∀ j, 3*n ≤ 4*(D j).m)

variable (T : ∀ j (e : pn j = p), Three D large v j e)
    (hit : ∀ i, pn (idx i) = p)

open Subgroup
variable {Y : Type u} [Group Y] {π : Y →* ∀ i, W i} {P : ι → Subgroup Y}
    (c : Slices π P) {s : Finset ι} (mem : ∀ i, idx i ∈ s)

open AxisScreen AxisHold
variable [Finite Y] {d r b₀ : ℕ} (amp : Ample n p d r b₀)
    (room : Room d a r) (fitK : 6*d ≤ 12*b₀*r)
    (pg : ∀ j ∈ s, IsPGroup p (P j ⊓ π.ker : Subgroup Y))

theorem period_prime (p : ℕ) : (period p).Prime := by
  unfold SliceLift.period
  split <;> decide

include many hit c mem amp room fitK pg
theorem joint (t : Fin 3 → Y)
    (pos : ∀ i, t i ∈ P (idx i)) (m : ∀ i, π (t i) = distribute D large idx p (letter p a i))
    (comm : ∀ i j, Commute (t i) (t j)) (per : ∀ i, t i ^ period p = 1) :
    Covered t p d a (10812*b₀) := by
  haveI : Fact (period p).Prime := ⟨period_prime p⟩
  haveI : Finite (view π P s).range := Finite.of_surjective _
    (view π P s).rangeRestrict_surjective
  let u : Fin 3 → ↥(s.sup P) := fun i => ⟨t i,(Finset.le_sup (f := P) (mem i)) (pos i)⟩
  have common : AxisOrbit.Common u (period p) :=
    ⟨fun i j => Subtype.ext (comm i j).eq,fun i => Subtype.ext (per i)⟩
  obtain ⟨w⟩ : Nonempty (Fin 2 ↪ Fin n) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin,Fintype.card_fin]; have := amp.space; have := amp.copies; omega)
  let B := fun j e => Classical.choice (plant (p := p) D large w many j e)
  let F := model D large idx w B hit c mem
  have lift : ∀ i, (view π P s).rangeRestrict (u i) = (F i).letter :=
    fun i => Subtype.ext ((m i).trans (value D large idx w B hit c mem i).symm)
  have result := matching _ (view π P s).rangeRestrict_surjective (SliceLift.kernel c pg)
    prime_to.symm common (by rwa [Fintype.card_fin]) (by simp) room fitK F
    (apart D large idx w B hit c mem) lift
  exact result.map (s.sup P).subtype

end QIso.AxisLetter

