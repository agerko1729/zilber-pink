import ZilberPink.AAZTorsor
import ZilberPink.AAZImage
import ZilberPink.AAZAction
import ZilberPink.AAZLine

/-!
# Low sections imply containment on the comparison germ

One detecting line suffices. Its comparison image need
only be given projectively on the component. In particular,
the scalar below may depend on the analytic point.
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

/-- Detector coordinates and equations for their projective image.
There is no Lie or graph displacement condition here. -/
def LowDetectorSection (I : Ultrafilter ℕ) (u : ℕ → ℕ) (z : ℕ → Vec ν) (Y : ℕ → Subvariety X) : Prop :=
  ∃ m k : ℕ, ∃ (v : ℕ → Word r m k → ℂ) (S : ℕ → Word r m k → JetRing n),
    (∀ j, LowHeight I u (fun a => C (σ := Fin ν) (v a j))) ∧
    (∀ j, LowHeight I u (fun a => S a j)) ∧
    ∀ᶠ a in (I : Filter ℕ), v a ≠ 0 ∧
      (∀ T : Mat r, T.det ≠ 0 → (∃ c : ℂ, c ≠ 0 ∧ (rho m k T).mulVec (v a) = c • v a) →
        T ∈ V.germGroup (Y a) D.i (b (z a))) ∧
      ∀ᶠ w in 𝓝 (z a), RepresentsBase (L := L) w → b w ∈ (Y a : Set X) →
        ∃ c : ℂ, c ≠ 0 ∧ (fun j => eval (π w) (S a j)) = c • (rho m k (D.c (L.q (π w)))).mulVec (v a)

theorem lowTorsor_of_section {Y : ℕ → Subvariety X} (hu : Tendsto u (I : Filter ℕ) atTop)
    (hz : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x))) (h : D.LowDetectorSection I u z Y) :
    D.LowTorsor I u z Y := by
  obtain ⟨m,k,v,S,hv,hS,hs⟩ := h
  obtain ⟨P,hP,he⟩ := exists_low_detector_action hu v hv
  let i : Fin n ↪ Fin ν := Fin.castAddEmb (r*r)
  obtain ⟨E,hE,h⟩ := exists_low_projective_tests hu i P S hP hS
  have hc := L.analytic.comp_of_eq (FrameTuple.analytic_base n r (D.graph x)) (FrameTuple.base_pack _ _)
  have h₀ : (L.q ∘ π) (D.graph x) = 0 := by
    simp only [Function.comp_apply,graph,lift,FrameTuple.base_pack,L.origin]
  have hdet : (FrameTuple.matrix n r (D.graph x)).det ≠ 0 := by
    simpa only [graph,lift,FrameTuple.matrix_pack,L.origin] using D.invertible
  have ha : Continuous (FrameTuple.matrix n r) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply (Fin.natAdd n (finProdFinEquiv (i,j)))
  have hq := ha.matrix_det.continuousAt.eventually_ne hdet
  have hp := (h₀ ▸ hc.continuousAt.tendsto).eventually D.eventually_shift
  refine ⟨E,hE,?_⟩
  filter_upwards [hs,hz.eventually (hp.and hq).eventually_nhds] with a hs hde
  filter_upwards [hs.2.2,hde] with w hh hh' hw hy
  obtain ⟨c,hc',hcs⟩ := hh hw hy
  let T := D.c (L.q (π w))
  have hi : T.det ≠ 0 := hh'.1.invertible
  have hsc (j) : eval (π w) (S a j) = c * (rho m k T).mulVec (v a) j := congrFun hcs j
  constructor
  · apply (h a _).mpr
    intro j l
    rw [he,he,show D.lift (π w) ∘ i = π w from FrameTuple.base_pack _ _,
      show FrameTuple.matrix n r (D.lift (π w)) = T from FrameTuple.matrix_pack _ _,hsc,hsc]
    ring
  intro heq
  apply hs.2.1 (D.marking w)
  · unfold marking
    rw [Matrix.det_mul]
    exact mul_ne_zero (T.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hi)).ne_zero hh'.2
  apply scalar_of_projective_section hi hh'.2 hs.1 _ c hc' hcs
  intro j l
  have hv' := (h a w).mp heq j l
  rwa [he,he] at hv'

theorem containment_of_lowSection (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : ∀ i, Negligible I u g (fun a => D.graph (y a) i - z a i)) (hg : Gap I u g z)
    (N : Locus.MaximalSystem I u z)
    (B : ProjectiveModel.BaseLocus (M := M) I u L.j (M.pointsOf (b ∘ z)) (b ∘ z))
    (ht : D.LowDetectorSection I u z B.Y) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (N.prime a) →
      D.marking w ∈ V.germGroup (B.Y a) D.i (b (z a)) := by
  have hz := tendsto_of_negligible_coords hu (D.germAnalytic_graph.continuousAt.tendsto.comp hy) hc
  exact D.containment_of_lowTorsor hM hu hy hc hg N B (D.lowTorsor_of_section hu.2 hz ht)

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
