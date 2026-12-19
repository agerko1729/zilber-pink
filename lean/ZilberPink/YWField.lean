import ZilberPink.YWVariation
import ZilberPink.YXGrid

/-!
# Logarithmic norms with locally approximable scalar functions

The approximants can depend on the disk, the sheet and
the vector. They need not satisfy any deck identity.
-/

namespace ZilberPink.Energy.Hermitian

open Set MeasureTheory Matrix

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : FlatCover F Ω) (ρ : F →* Mat r)

structure LogField where
  value : Ω → Vec r → ℝ
  homogeneous : ∀ p, LogHomogeneous (value p)
  deck : ∀ a p v, value (X.deck a p) v = value p ((ρ a).mulVec v)
  integrable : ∀ (D : Disk) (L : DiskLift X.proj D) (v : Vec r),
    v ≠ 0 → Integrable (fun z => value (L.lift z) v) D.prob

namespace LogField

variable {X ρ} (f : LogField X ρ) {D E : Disk} (L : DiskLift X.proj D) (K : DiskLift X.proj E)

def Bounded (U : Set ℂ) (e : ℝ) : Prop :=
  ∀ (D : Disk) (L : DiskLift X.proj D), D.region ⊆ U → ∀ v ≠ 0,
    D.LocallyApproximated (fun z => f.value (L.lift z) v) e

noncomputable def mean (v : Vec r) := ∫ z, f.value (L.lift z) v ∂D.prob

theorem homogeneous_mean : LogHomogeneous (f.mean L) := by
  intro a ha v hv
  unfold mean
  simp_rw [f.homogeneous _ a ha v hv]
  rw [integral_add (integrable_const _) (f.integrable D L v hv)]
  simp

theorem same (h : E = D) (hc : K.lift E.center = L.lift D.center) (v : Vec r) :
    f.mean K v = f.mean L v := by
  subst E
  have hm : D.center ∈ D.region := Metric.mem_closedBall_self D.pos.le
  have he := K.agree L X.cover ⟨hm, hm⟩ hc
  exact integral_congr_ae (D.carried.mono fun z hz => congrArg (fun p => f.value p v) (he ⟨hz, hz⟩))

theorem translated (h : E = D) (a : F) (hc : K.lift E.center = X.deck a (L.lift D.center)) (v : Vec r) :
    f.mean K v = f.mean L ((ρ a).mulVec v) := by
  rw [f.same (X.translate L a) K h hc v]
  unfold mean
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => f.deck a (L.lift z) v)

theorem next {U : Set ℂ} {e : ℝ} (h : f.Bounded U e) (hd : D.region ⊆ U) (he : E.region ⊆ U)
    (hn : D.Next E) (ho : EqOn L.lift K.lift (D.region ∩ E.region)) {v : Vec r} (hv : v ≠ 0) :
    |f.mean L v - f.mean K v| ≤ 256 * Real.sqrt e := by
  have h₁ := h D L hd v hv
  have h₂ := h E K he v hv
  have hh : EqOn (fun z => f.value (L.lift z) v) (fun z => f.value (K.lift z) v)
      (D.lens E).region := fun z hz => congrArg (fun p => f.value p v) (ho (hn.lens_subset hz))
  refine (hn.mean_le_of_variation hh h₁.1 h₂.1 (D.deviation_approximated h₁)
    (E.deviation_approximated h₂)).trans_eq ?_
  ring

end LogField
end ZilberPink.Energy.Hermitian
