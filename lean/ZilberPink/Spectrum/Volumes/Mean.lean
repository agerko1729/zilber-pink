import ZilberPink.Spectrum.Volumes.Pivots
import ZilberPink.Spectrum.Volumes.Sectors
import ZilberPink.Spectrum.Bridge.Statement

/-!
# The limit of the normalized local matrix price

One evaluation is used for all hub positions. Every sample
gives a finite limit, without any use of the bridge estimate.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Thermal Thermal.Matrices MeasureTheory Tensor Filter
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] {q d l : ℕ}
variable [IsTotallyComplex K] {W : Config ℂ → ℝ} {F : ModularFamily K W}
    {τ : ℝ} (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (e : (∀ i, D i) ≃ Fin d)
    {T : Matrix (Matrices.Index q d) (Matrices.Index l d) K} (σ : K →+* ℂ)
    (P : Pivots (T.map σ)) (s : Fin l → ℝ) (B : MatrixBounds T)
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

local notation "J" => matrixLaw ht hw hd h D e σ P s B μ

theorem matrix_hubs : (J).HubBounds := by
  constructor
  · intro a b ha hab z
    exact z.2.scored_hub ht hw hd D e (Placement.plane h) z.1 ha hab P.row P.dim
      ((T.map σ).map (atPlace σ z.1)) s
  intro z a ha p hp w
  exact z.2.matrixPrice_pivot ht hw hd D e (Placement.plane h) z.1 ha (P.map (atPlace σ z.1)) hp w

theorem matrix_volume :
    ∃ vol : InfinitePlace K × Evaluation F τ → ℝ,
      ∀ z, Tendsto (fun a => (J).sectors.normalized a z) atTop (𝓝 (vol z)) :=
  (J).volume_limit (matrix_hubs ht hw hd h D e σ P s B μ)

end
end ZilberPink.Spectrum.Adelic

/-!
## Mean error for scored constant matrices

The estimate of Appendix A.1 uses the same stationary law
for every matrix, every assignment of scores and every
displacement. Only the unscored matrix is arithmetic.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Thermal Thermal.Matrices MeasureTheory Tensor Filter
open scoped Topology
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] {q d l : ℕ}
variable [IsTotallyComplex K] {W : Config ℂ → ℝ} {F : ModularFamily K W}
    {τ : ℝ} (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (e : (∀ i, D i) ≃ Fin d)
    {T : Matrix (Matrices.Index q d) (Matrices.Index l d) K} (σ : K →+* ℂ)
    (P : Pivots (T.map σ)) (s : Fin l → ℝ) (B : MatrixBounds T)
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

local notation "J" => matrixLaw ht hw hd h D e σ P s B μ

omit [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
     [BorelSpace (Evaluation F τ)] [IsTotallyComplex K] [∀ i, Nonempty (D i)] in
theorem sector_bridges (hb : AllBridges μ) : SectorBridges h D e σ μ (T:=T) := by
  intro a _ g hg i
  have hu := hb (sectorSites h a) (splitSector D e σ i) side (d^i.p) (splitSector_dim D e σ i) g hg
  have he : Phase.separate side (sectorSites h a).point g = Placement.displaced h a g := by
    funext j
    rcases j with ⟨_|_, _|k⟩ <;> rfl
  rw [← he]
  rw [Nat.cast_pow,Real.log_pow] at hu
  exact hu

/-- The same place-independent target works at every displacement. -/
theorem AllBridges.matrix_mean (hb : AllBridges μ) :
    ∃ vol : InfinitePlace K × Evaluation F τ → ℝ,
      (∀ z, Tendsto (fun a => (J).sectors.normalized a z) atTop (𝓝 (vol z))) ∧
      Integrable (fun z => |vol z - (J).spectrum.center|) (infiniteLaw μ) ∧
      ∀ g, 0 < g →
        (∫ z, |vol z - (J).spectrum.center| ∂infiniteLaw μ) ≤
          2*τ*B.total + τ/2*Real.log q + 2*g*Placement.flagCost κ q l +
          Real.log 2/(2*g)*τ^2*Real.log d := by
  obtain ⟨V,hV⟩ := matrix_volume ht hw hd h D e σ P s B μ
  have he := sectors_bridge ht hw hd h D e σ P s B μ (sector_bridges h D e σ μ hb)
  refine ⟨V,hV,((J).sectors.mean_error he hV zero_lt_one).1,fun g hg => ?_⟩
  rw [← matrix_budget ht hw hd h D e σ P s B μ]
  exact ((J).sectors.mean_error he hV hg).2

end
end ZilberPink.Spectrum.Adelic
