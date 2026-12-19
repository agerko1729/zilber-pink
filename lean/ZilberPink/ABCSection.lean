import ZilberPink.ABCResidue
import ZilberPink.ABCSmall
import ZilberPink.AAZSection

/-!
# What must be estimated on low arithmetic components

The hypothesis about sections only mentions sequences
on the base. It tests small integral detectors of the
generic group on their own component. The representative
of a frame in the residue is not an input to that hypothesis.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

/-- The comparison image of each indicated detector line
is given locally by polynomials of low height. -/
def HasSmallSections (I : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) : Prop :=
  ∀ (Y : ℕ → Subvariety X) (t : ℕ → X), Tendsto (M.point ∘ t) (I : Filter ℕ) (𝓝 (M.point x)) →
    Subpower I (M.chartCost ∘ Y) u →
    (∀ᶠ a in (I : Filter ℕ), Chow.DefinedOverAlgebraics M.chow (Y a : Set X)) →
    M.BaseSamples I u g L.j Y t →
    (∃ k : ℕ, ∀ᶠ a in (I : Filter ℕ), Nonempty (M.ImmersedPlot (Y a) (t a) k)) →
    let f := basisFormats r (MatrixWords.characterDegree V.weight V.label)
    ∀ (k : Fin (3*f.2+1)) (v : ℕ → Word r f.1 k.val → ℂ),
      (∀ᶠ a in (I : Filter ℕ), DetectsWithin (v a) (V.germGroup (Y a) D.i (t a)) (u a)) →
      ∃ S : ℕ → Word r f.1 k.val → JetRing n, (∀ j, LowHeight I u (fun a => S a j)) ∧
        ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (M.chart L.j (t a)),
          M.chart L.j (L.g (L.q w)) = w → L.g (L.q w) ∈ (Y a : Set X) →
          ∃ c : ℂ, c ≠ 0 ∧ (fun j => eval w (S a j)) = c • (rho f.1 k.val (D.c (L.q w))).mulVec (v a)

theorem lowDetectorSection_of_small (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)) (hg : Gap I u g z)
    (N : Locus.MaximalSystem I u z)
    (B : ProjectiveModel.BaseLocus (M := M) I u L.j (M.pointsOf (b ∘ z)) (b ∘ z))
    (hh : V.HasIntrinsicEstimate Set.univ) (h : D.HasSmallSections I u g) :
    D.LowDetectorSection I u z B.Y := by
  obtain ⟨hv,hb,hcost,hd,himm⟩ := D.projected_samples hM hu hy hc hg N B
  have hH := subpower_intrinsicHeight_of_chartCost hu.2 hh hd hcost
  obtain ⟨k,v,hdv⟩ := D.exists_small_detector hs hu.2 hv himm hH
  obtain ⟨S,hS,he⟩ := h B.Y (b ∘ z) hv hcost hd hb ⟨_,himm⟩ k v hdv
  refine ⟨_,k.val,v,S,fun j => ?_,hS,?_⟩
  · exact lowHeight_scalar_of_integral hu.2 ν _ (hdv.mono fun _ h => ⟨h.1 j,h.2.2.1 j⟩)
  filter_upwards [hdv,he,D.residue_represents hM hu hy hc hg N] with a hdv he hr
  refine ⟨hdv.2.1,fun T hT hv => (hdv.2.2.2 T).mpr ⟨hT,hv⟩,?_⟩
  have h₀ : M.chart L.j ((b ∘ z) a) = π (z a) := hr.self_of_nhds (N.chart a).center_mem
  rw [h₀] at he
  exact (FrameTuple.analytic_base n r (z a)).continuousAt.tendsto.eventually he

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
