import ZilberPink.Energy.Upper
import Mathlib.Topology.Order.IntermediateValue

/-!
# The doubling subarc in §3.3

Continuity suffices for finding the subarc. In particular the lifted
energy need not be differentiable or monotone even along the subarc.
-/

namespace ZilberPink.Energy

open Set MeasureTheory

/-- Take the first hit of the upper level and the last preceding hit of
the lower one. On the closed interval between the two hits the values
stay in the closed level band. -/
theorem band_subarc {f : ℝ → ℝ} {a b L U : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hL : f a = L) (hU : U ≤ f b) (hLU : L < U) :
    ∃ s t : ℝ, a ≤ s ∧ s < t ∧ t ≤ b ∧ f s = L ∧ f t = U ∧
      ∀ z ∈ Icc s t, f z ∈ Icc L U := by
  let hits := fun z v => Icc a z ∩ f ⁻¹' {v}
  have hcmp (z v : ℝ) (hz : z ≤ b) : IsCompact (hits z v) := by
    have hcz := hc.mono (Icc_subset_Icc le_rfl hz)
    exact isCompact_Icc.of_isClosed_subset
      (hcz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hab hc ⟨by linarith, hU⟩
  obtain ⟨t, ⟨⟨hat, htb⟩, ht⟩, hmin⟩ :=
    (hcmp b U le_rfl).exists_isLeast ⟨u, hu, he⟩
  obtain ⟨s, ⟨⟨has, hst⟩, hs⟩, hmax⟩ :=
    (hcmp t L htb).exists_isGreatest ⟨a, ⟨le_rfl, hat⟩, hL⟩
  change f s = L at hs
  change f t = U at ht
  have hst' : s < t := lt_of_le_of_ne hst (fun h => hLU.ne (hs ▸ h ▸ ht))
  refine ⟨s, t, has, hst', htb, hs, ht, ?_⟩
  rintro z ⟨hsz, hzt⟩
  constructor
  · by_contra! hn
    have hcz := hc.mono (Icc_subset_Icc (has.trans hsz) htb)
    obtain ⟨v, ⟨hzv, hvt⟩, hv⟩ := intermediate_value_Icc hzt hcz ⟨hn.le, ht ▸ hLU.le⟩
    have hvs := hmax ⟨⟨has.trans (hsz.trans hzv), hvt⟩, hv⟩
    have : s = z := le_antisymm hsz (hzv.trans hvs)
    exact hn.ne (this ▸ hs)
  · by_contra! hn
    have hcz := hc.mono (Icc_subset_Icc has (hzt.trans htb))
    obtain ⟨v, ⟨hsv, hvz⟩, hv⟩ := intermediate_value_Icc hsz hcz ⟨hs ▸ hLU.le, hn.le⟩
    have htv := hmin ⟨⟨has.trans hsv, hvz.trans (hzt.trans htb)⟩, hv⟩
    have : t = z := le_antisymm (htv.trans hvz) hzt
    exact hn.ne' (this ▸ ht)

/-- Distinct endpoints over the same marked parameter and low-energy
uniqueness imply that the path contains a doubling subarc. -/
theorem doubling_subarc {F : Type*} {x y : F} {e : F → ℝ} {A : ℝ}
    (hpos : 0 < e x) (hA : 1 + 8 * e x ≤ A)
    (huniq : Set.Subsingleton {v | e v ≤ 2 * A}) (hne : y ≠ x)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) (hx : f 0 = e x) (hy : f 1 = e y) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ f s = e x ∧ f t = 2 * e x ∧
      ∀ z ∈ Icc s t, f z ∈ Icc (e x) (2 * e x) := by
  have hh : 2 * A < e y := by
    by_contra! hn
    exact hne (huniq hn (show e x ≤ 2 * A by linarith))
  exact band_subarc zero_le_one hc hx (by linarith) (by linarith)

/-- Supply the path estimates by verifying the measured estimates only
on doubling subarcs. Here `F` is the set of lifts above the marked point
on the finite cover, with an inclusion into the ambient character space. -/
theorem pathEstimates_of_subarcs {G X F Ω : Type*} [Group G] [MulAction G X] [MeasurableSpace Ω]
    {c : Constants} {b : Parameters} {m R P U V L : ℝ} {S : Set G} {H : Subgroup G}
    (x : F) (char : F → X) (endpoint : G → F) (e : F → ℝ) (path : G → ℝ → ℝ)
    (he : e x = b.E) (hend : ∀ g ∈ S, char (endpoint g) = g • char x)
    (hpath : ∀ g ∈ S, ContinuousOn (path g) (Icc 0 1) ∧
      path g 0 = e x ∧ path g 1 = e (endpoint g))
    (huniq : ∀ T A, Admissible c b m T A → Set.Subsingleton {v | e v ≤ 2 * A})
    (hgen : Subgroup.closure S = H)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hstep : R * P = c.step) (hu : max U (2 * V * L) ≤ c.upper)
    (hchain : ∀ T A, Admissible c b m T A → ∀ g ∈ S, ∀ s t : ℝ,
      0 ≤ s → s < t → t ≤ 1 → path g s = b.E → path g t = 2 * b.E →
      (∀ z ∈ Icc s t, path g z ∈ Icc b.E (2 * b.E)) →
      ∃ w : MeasuredChain Ω b.E R P, (w.last + 1 : ℕ) ≤ c.count * b.d * b.p * b.K ∧
        Nonempty (CutoffEstimate Ω (b.d * b.p) T A U V L (∫ y, w.test y ∂w.lap))) :
    PathEstimates c b m S H (char x) := by
  apply pathEstimates_of_integrals (Ω := Ω) hgen hR hL hstep hu
  intro T A ha g hg hn
  have hne : endpoint g ≠ x := by
    intro h
    exact hn ((hend g hg).symm.trans (congrArg char h))
  obtain ⟨hc, hx, hy⟩ := hpath g hg
  have hs := doubling_subarc (he.symm ▸ b.hE) (he.symm ▸ ha.cutoff)
    (huniq T A ha) hne hc hx hy
  rw [he] at hs
  obtain ⟨s, t, hs, hst, ht, hl, hh, hv⟩ := hs
  exact hchain T A ha g hg s t hs hst ht hl hh hv

end ZilberPink.Energy
