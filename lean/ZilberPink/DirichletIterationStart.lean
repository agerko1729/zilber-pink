import ZilberPink.DirichletIterationTrial
import ZilberPink.DirichletIterationContest
import ZilberPink.TrialSmoothFamily

/-!
# From the infimum to smooth competitors with common end values
-/

namespace ZilberPink.Energy.Dirichlet.Deformation

open Function Filter Set Matrix Cut Hermitian MeasureTheory Weighted
open scoped Topology
noncomputable section

variable {F Ω : Type} [Group F] [TopologicalSpace Ω] [Nonempty Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {U W : Set ℂ} (B : Deformation U)
    {P : Finset ℂ} (hp : X.base = (P : Set ℂ)ᶜ) {L : FlatMetric X ρ}
    (hi : IntegrableOn L.baseDensity X.base) {e : ℂ → ℝ} {ε M : ℝ}

private theorem tolerance (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ 4*d ≤ 1 ∧ volume.real W * (6*d) < ε := by
  let d := min (1/4) (ε/(6*(1+volume.real W)))
  have ha : 0 < 6*(1+volume.real W) := by positivity
  have hd : 0 < d := lt_min (by norm_num) (div_pos hε ha)
  have hu : d ≤ 1/4 := min_le_left _ _
  have he : d*(6*(1+volume.real W)) ≤ ε := (le_div_iff₀ ha).mp (min_le_right _ _)
  exact ⟨d,hd,by linarith only [hu],by linarith only [he,hd]⟩

include hp hi in
theorem exists_seed (ho : IsOpen U) (hw : IsCompact W) (hu : W ⊆ U) (hne : W.Nonempty)
    (he : ContinuousOn e W) (heq : ∀ t ∈ W, e t = 16*wholeEnergy (B.covers X t) ρ)
    (hM : ∀ t ∈ W, e t ≤ M) (hε : 0 < ε) :
    Nonempty (Seed B X ρ W e ε (volume.real W*(2*(M+1))+1)) := by
  classical
  obtain ⟨d,hd,hd',he'⟩ := tolerance (W := W) hε
  obtain ⟨I,hI,H,K,hc,hk,hag,hint,hm,hbest⟩ := B.finite_trials hp hi hw hu hne he heq hd
  let i₀ : ↥I := ⟨hI.choose,hI.choose_spec⟩
  have hE : Exhausts (round P 1 1) X.base := hp.symm ▸ round_exhausts P 1 zero_lt_one
  obtain ⟨n,hn,ht⟩ := ((hE.eventually_interior K hc hk).and
    ((hE.tail (hint i₀)).eventually (eventually_lt_nhds hd))).exists
  let D := round P 1 1 n
  have hD : IsCompact D := hE.compact n
  have hx : D ⊆ X.base := hE.inside n
  obtain ⟨G,hg,hs,ho',hcost,htail⟩ := B.exists_smooth_competitors H hint hc hn hD hx
    (fun p h i j => (hag i p h).trans (hag j p h).symm) hd
  let Q : ↥I → Packet X ρ D := fun i => Packet.constant (G i) (fun p hp' => hs p hp' i)
  have hle (i : ↥I) (t : ℂ) : (Q i).price B t ≤ B.movedTotal (H i) t + d := by
    have hh : (B.reference (G i) t).total (B.domains D t) ≤ B.movedTotal (G i) t :=
      setIntegral_mono_set (B.integrable (hg i) t) (.of_forall (B.reference (G i) t).baseDensity_nonneg)
        (.of_forall (image_mono hx))
    exact hh.trans (hcost i t)
  have h₀ (t : ℂ) (ht' : t ∈ W) : 0 ≤ e t := by
    rw [heq t ht']
    exact mul_nonneg (by norm_num) (wholeEnergy_nonneg ⟨_,B.reference L t,B.integrable hi t,rfl⟩)
  have hτ (t : ℂ) : (B.reference (G i₀) t).total ((B.covers X t).base \ B.domains D t) ≤ 4*d := by
    have hh : (G i₀).total (X.base \ D) ≤ (H i₀).total (X.base \ D) + d := htail i₀
    have ha := B.tail_le (G i₀) t hD.isClosed (hg i₀)
    change (H i₀).total (X.base \ D) < d at ht
    linarith only [hh,ha,ht]
  have hQ (i : ↥I) (t : ℂ) : (Q i).price still t ≤ 2*(M+1) := by
    rw [(Q i).price_still hD hx t]
    have ha : (G i).total D ≤ 2*(Q i).price B i.val.val := (B.compact_distortion (G i) i.val.val hD hx).2
    change (G i).total D ≤ _
    linarith only [ha,hle i i.val.val,hm i,hM i.val.val i.val.property,hd']
  have hb (t : ℂ) (ht' : t ∈ W) : ∃ i, (Q i).price B t + 4*d - e t < 6*d := by
    obtain ⟨i,hb⟩ := hbest t ht'
    exact ⟨i,by linarith only [hb,hle i t]⟩
  exact seed_of_competitors B ho hw hu he h₀ hD hx (core_null _ _ _) Q i₀ (fun _ => rfl)
    (fun i p hp' => ho' p hp' i i₀) (hg i₀) ⟨by positivity,hd'⟩ (fun t _ => hτ t) hQ hb he'

end
end ZilberPink.Energy.Dirichlet.Deformation
