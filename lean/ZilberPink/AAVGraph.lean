import ZilberPink.AAVRows
import ZilberPink.AAVCorrection

/-!
# Lifting a representative with gap to a holomorphic graph

Near a fixed interior limit, the required analytic bounds
follow from holomorphicity. A low matrix computes the differential
in injective target coordinates. The geometric hypothesis is
local containment in the image of the tangent differential.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates Separation PrimeChart
open scoped Topology

variable {n b : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x z : ℕ → Vec n} {c : Vec n}
    (N : MaximalSystem L u z) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {φ : Vec n → E} {A : ℕ → Matrix (Fin b) (Fin n) (JetRing n)} {R : Vec n → E →L[ℂ] Vec b}

theorem exists_gap_graph_zero (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hg : Gap L u g z) (hz : Tendsto z (L : Filter ℕ) (𝓝 c)) (ha : AnalyticAt ℂ φ c)
    (hsmall : NegligibleNorm L u g (φ ∘ z)) (hA : LowMatrix L u A) (hR : ContinuousAt R c)
    (hfac : ∀ᶠ a in (L : Filter ℕ), Function.Injective (R (z a)) ∧
      ∀ v ∈ zariskiTangent (N.prime a) (z a), R (z a) (fderiv ℂ φ (z a) v) = (systemAt A z a).mulVec v)
    (hsur : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (N.prime a) →
      ∃ v ∈ zariskiTangent (N.prime a) (z a), fderiv ℂ φ (z a) v = φ w) :
    ∃ y : ℕ → Vec n, (∀ i, Negligible L u g (fun a => z a i - y a i)) ∧ Gap L u g y ∧
      ∀ᶠ a in (L : Filter ℕ), φ (y a) = 0 := by
  have hm (i) := Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp hz i)
  have ht := N.tangentSpace_eq
  let D := fun a => fderiv ℂ φ (z a)
  have hd : ModerateNorm L u g D := ModerateNorm.of_tendsto hu (ha.fderiv.continuousAt.tendsto.comp hz)
  have hr : ModerateNorm L u g (R ∘ z) := ModerateNorm.of_tendsto hu (hR.tendsto.comp hz)
  obtain ⟨B,hB,hs⟩ := N.section_of_rows hu hm hg hA hr (D := D) (by
    filter_upwards [hfac,ht] with a hfac ht
    rwa [ht])
  obtain ⟨y,hy,hg,he⟩ := N.exists_gap_zero_of_section (φ := fun _ => φ) hu hm hg hsmall (by
    intro w hw
    have hw' := tendsto_of_negligible_coords hu hz ((negligibleNorm_vec hu).mp hw)
    refine ⟨hw'.eventually ha.eventually_analyticAt,?_⟩
    exact (negligibleNorm_analytic hu hz hw ha.fderiv).of_le (.of_forall fun _ => (norm_sub_rev ..).le))
    hd hB hs (by
      filter_upwards [hsur,ht] with a hs ht
      rwa [ht])
  exact ⟨y,(negligibleNorm_vec hu).mp hy,hg,he.mono fun _ h => h.1⟩

theorem exists_gap_graph_of_close (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hg : Gap L u g z) (hx : Tendsto x (L : Filter ℕ) (𝓝 c))
    (he : ∀ i, Negligible L u g (fun a => x a i - z a i)) (ha : AnalyticAt ℂ φ c)
    (hzero : ∀ᶠ a in (L : Filter ℕ), φ (x a) = 0) (hA : LowMatrix L u A) (hR : ContinuousAt R c)
    (hfac : ∀ᶠ a in (L : Filter ℕ), Function.Injective (R (z a)) ∧
      ∀ v ∈ zariskiTangent (N.prime a) (z a), R (z a) (fderiv ℂ φ (z a) v) = (systemAt A z a).mulVec v)
    (hsur : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (N.prime a) →
      ∃ v ∈ zariskiTangent (N.prime a) (z a), fderiv ℂ φ (z a) v = φ w) :
    ∃ y : ℕ → Vec n, (∀ i, Negligible L u g (fun a => x a i - y a i)) ∧ Gap L u g y ∧
      ∀ᶠ a in (L : Filter ℕ), φ (y a) = 0 := by
  have hz := tendsto_of_negligible_coords hu hx he
  have h := negligibleNorm_analytic hu hx ((negligibleNorm_vec hu).mpr he) ha
  have hsmall : NegligibleNorm L u g (φ ∘ z) :=
    h.of_le (hzero.mono fun _ ha => by simp only [Function.comp_apply,ha,zero_sub,norm_neg,le_refl])
  obtain ⟨y,hy,hg,hh⟩ := N.exists_gap_graph_zero hu hg hz ha hsmall hA hR hfac hsur
  exact ⟨y,fun i => by simpa only [sub_add_sub_cancel] using (he i).add hu (hy i),hg,hh⟩

end ZilberPink.Precision.Locus.MaximalSystem
