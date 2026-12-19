import ZilberPink.LogarithmicJetScale
import ZilberPink.LogarithmicJetEstimate
import ZilberPink.HorizontalJetComparison

/-!
# Testing optimal members at the intermediate scale

The predicted polynomial height bound is needed for
the component of the sampled representative. The
component can be identified with the original member
only after the defect comparison.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


variable {τ : ℝ} {b : ℕ → X} {Z : ℕ → Subvariety X} {A : Set X}

/-- The two bounds may be tested on different representatives. -/
def HasBandTest (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (y : ℕ → X) : Prop :=
  D.HasDropJetTest I u g y ∧ ∃ z, ∃ P : D.Representative I u g y z, ∃ N : ℕ,
    ∀ᶠ a in (I : Filter ℕ), V.intrinsicHeight (P.B.Y a) ≤ (u a)^N

theorem exclude_band_samples (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A)
    (hi : (I : Filter ℕ) ≤ atTop) (hz : ∀ a, Z a ∈ optima V.data.e (M.arithmeticInside A))
    (hcost : ∀ a, a+2 ≤ M.chartCost (Z a))
    (heq : u = V.bandScale ∘ Z) (hτ : 0 ≤ τ) (hg : τ < g) (hc : ((5*(2+ν) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)))
    (hbase : M.BaseSamples I u τ L.j Z b)
    (hj : ∀ y, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
      (∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X)) → D.HasBandTest I u g y) : False := by
  have hu : 0 ≤ τ ∧ Tendsto u (I : Filter ℕ) atTop := ⟨hτ,heq.symm ▸ V.tendsto_bandScale hi hcost⟩
  have hb : ∀ᶠ a in (I : Filter ℕ), b a ∈ (Z a : Set X) ∧ (Z a : Set X) ⊆ A :=
    hbase.mem.mono fun a h => ⟨h.1,(hz a).1.1⟩
  have hh (C : ℕ) : ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (Z a) ≤ 2^bandBits (u a) := by
    filter_upwards [hu.2.eventually (eventually_ge_atTop C)] with a ha
    exact mul_le_bandBits (show V.bandScale (Z a) ≤ u a by rw [heq]; rfl) ha
  have hu' : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop := ⟨hu.1.trans hg.le,hu.2⟩
  have hdim : ∀ᶠ a in (I : Filter ℕ), ∃ k : Fin (n+1), (Order.height (Z a)).toNat = k.val :=
    .of_forall fun a => ⟨⟨_,Nat.lt_succ_of_le (ENat.toNat_le_of_le_coe (M.height_lt_ambient (Z a)).le)⟩,rfl⟩
  obtain ⟨k,hd⟩ := Ultrafilter.eventually_exists_iff.mp hdim
  have hxi : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  obtain ⟨y,s,W,hy,_,hW,hb',hplot⟩ := ProjectiveModel.exists_samples_near hs hu hg hc ht hxi D.germAnalytic_graph
    (M.near_of_forall x D.graph_projection) (hb.mono fun _ h => h.1) hd
  have ha : ∀ᶠ a in (I : Filter ℕ), y a ∈ A := (hb.and hplot).mono fun _ h => h.1.2 h.2.1
  obtain ⟨hjet,w,Q,N,hQ⟩ := hj y hy (hplot.mono fun _ h => h.1)
  obtain ⟨z,P,he⟩ := hjet.defect_le_of_bits hs hM hu' hy hd hW (hplot.mono fun _ h => h.2.2)
    (subpower_bandBits hu.2) hh
  let t := (L.g ∘ L.q ∘ FrameTuple.base n r) ∘ z
  have hP := D.residue_baseSamples hM hu' hy P.close P.gap P.N
  have hc (i) : Negligible I u g (fun a => M.chart L.j (y a) i - M.chart L.j (t a) i) := by
    apply (P.close (Fin.castAdd (r*r) i)).congr
    filter_upwards [P.chart hM hu' hy] with a h
    have he : FrameTuple.base n r (D.graph (y a)) = M.chart L.j (y a) := FrameTuple.base_pack _ _
    exact congrArg₂ (· - ·) (congrFun he i) (congrFun h.symm i)
  have hm (i) : Moderate I u g (fun a => M.chart L.j (y a) i) :=
    Sampling.moderate_of_limit hu' (tendsto_pi_nhds.mp ((M.continuousAt_chart hxi).tendsto.comp hy) i)
  have htA := hP.mem_of_negligible hu' hm hc hA (ha.and (hplot.mono fun _ h => h.2.1))
  obtain ⟨hsmall,hdef⟩ := P.B.small hP hu.2 hM
  obtain ⟨C⟩ := (hb' hbase).exists_locus hu.2
  have hZ : Z =ᶠ[(I : Filter ℕ)] P.B.Y := by
    filter_upwards [C.eq_of_residue P.B (hb' hbase) hP hu' hM hm hc,C.contains,
      P.B.inside_of_defined hP hu.2 hA htA,hdef,he] with a hY hle ha hd he
    by_contra hn
    exact he.not_gt ((hz a).2 _ ⟨ha,hd⟩ (lt_of_le_of_ne (hY ▸ hle) hn))
  have hl : Subpower I (M.chartCost ∘ Z) (V.bandScale ∘ Z) := by
    rw [← heq]
    intro k
    filter_upwards [hsmall k,hZ] with a h he
    simpa only [Function.comp_apply,he] using h
  apply V.bandScale_contradiction hi hcost hl (N := N)
  filter_upwards [hZ,P.component_eq Q hM hu' hy,hQ] with a he he' h
  rw [← he',← he,heq] at h
  exact h

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
