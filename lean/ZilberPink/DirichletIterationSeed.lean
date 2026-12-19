import ZilberPink.DirichletIterationDistortion
import ZilberPink.DirichletIterationTranslation
import ZilberPink.DirichletIterationMass
import ZilberPink.DirichletWeightedApprox

/-!
# Initial competitors and the lower bound at every mesh step
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Function Filter Set Matrix Cut Hermitian MeasureTheory
open scoped Topology ContDiff
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U K W : Set ℂ} (B : Deformation U)

structure Seed (X : FlatCover F Ω) (ρ : F →* Mat r) (W : Set ℂ) (e : ℂ → ℝ) (ε M : ℝ) where
  K : Set ℂ
  compact : IsCompact K
  inside : K ⊆ X.base
  null : volume (frontier K) = 0
  packet : Packet X ρ K
  repeats : packet.Repeats
  tail : FlatMetric X ρ
  same : AgreesOutside (packet.metric 0) tail K
  integrable : IntegrableOn tail.baseDensity X.base
  τ : ℝ
  bounds : τ ∈ Icc 0 1
  small : ∀ t ∈ W, (B.reference tail t).total ((B.covers X t).base \ B.domains K t) ≤ τ
  initial : (∫ t in W, packet.price B t + τ - e t) ≤ ε
  mass : ∀ a : ℂ, (∫ t in W, packet.price Deformation.still (t+a)) ≤ M

theorem agrees_moved {H L : FlatMetric X ρ} (h : AgreesOutside H L K) (t : ℂ) :
    AgreesOutside (B.reference H t) (B.reference L t) (B.domains K t) :=
  fun p hp => h p (fun hz => hp (mem_image_of_mem _ hz))

namespace Packet

variable (P : Packet X ρ K)

theorem price_still (hc : IsCompact K) (hk : K ⊆ X.base) (t : ℂ) :
    P.price Deformation.still t = (P.metric t).total K :=
  Deformation.total_still _ _ hc.isClosed.measurableSet hk

theorem price_nonneg (t : ℂ) : 0 ≤ P.price B t := integral_nonneg (B.reference (P.metric t) t).baseDensity_nonneg

theorem price_le (hc : IsCompact K) (hk : K ⊆ X.base) (t : ℂ) :
    P.price B t ≤ 2 * P.price Deformation.still t := by
  rw [P.price_still hc hk t]
  exact (B.compact_distortion (P.metric t) t hc hk).1

theorem continuousOn_price [Nonempty Ω] (hc : IsCompact K) (hk : K ⊆ X.base)
    (hn : volume (frontier K) = 0) (ho : IsOpen U) : ContinuousOn (P.price B) U :=
  fun t ht => (P.smooth_price B t ho hc hk hn ht).at.continuousAt.continuousWithinAt

end Packet

namespace Seed

variable {B} {ε M s : ℝ} {e : ℂ → ℝ} {c : ℂ} (D : Seed B X ρ W e ε M)

theorem lower (he : ∀ t ∈ W, e t = 16*wholeEnergy (B.covers X t) ρ)
    (h : Small c s) (j : ℕ) {t : ℂ} (ht : t ∈ W) :
    e t ≤ (D.packet.iterate h j).price B t + D.τ := by
  let A := (D.packet.iterate h j).metric t
  have ha : AgreesOutside A D.tail D.K := fun p hp =>
    (D.packet.iterate_fixed h j (fun hi => hp (interior_subset hi)) t).trans (D.same p hp)
  have hl := (agrees_moved B ha t).lower Subset.rfl (D.compact.image (B.e t).continuous)
    (image_mono D.inside) (B.integrable D.integrable t)
  rw [he t ht]
  change _ ≤ (B.reference A t).total (B.domains D.K t) + D.τ
  linarith only [hl,D.small t ht]

end Seed
end
end ZilberPink.Energy.Dirichlet.Weighted
