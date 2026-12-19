import ZilberPink.ABSFiltered
import ZilberPink.BoundaryFlags

/-!
# Boundary equations from finitely many untwisted tensor branches

Work near one boundary point of the cone presentation. An invertible
matrix may change with the point and may be unbounded. In the
untwisted frame, finitely many holomorphic tensor representatives
up to scalar suffice to test the Hodge condition. The frame need
not be invertible or polarizable at the boundary itself.
-/

namespace ZilberPink.Coordinates.Variation

open ComplexGerms Filter Set Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r m k d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (i : X) (v : Word r m k → ℂ)

/-- A boundary description for one integral orbit. All listed
representatives must come from actual integral isometry copies.
Every balanced copy must occur. The twisting matrices are common
to the filtration and the list at a given point. -/
def TensorBranchesAt (b : Vec n) : Prop :=
  ∃ (F : Vec n → Mat r) (J : Finset (Vec n → Word r m k → ℂ)),
    (∀ s t, AnalyticAt ℂ (fun z => F z s t) b) ∧
    (∀ g ∈ J, ∀ s, AnalyticAt ℂ (fun z => g z s) b) ∧
    ∀ᶠ z in 𝓝 b, ∀ (x : X) (a : ℂ), a ≠ 0 → z = a • M.rep x →
      (F z).det ≠ 0 ∧ ∃ T : Mat r, T.det ≠ 0 ∧
        (∀ p, step V.label (T * F z) p = step V.label (V.H x x) p) ∧
        (∀ g ∈ J, ∃ u ∈ copies (V.Q i) (V.Q x) v, ∃ c : ℂ, c ≠ 0 ∧
          u = c • (rho m k T).mulVec (g z)) ∧
        (∀ u ∈ copies (V.Q i) (V.Q x) v, Balanced V.weight V.label (V.H x x) u →
          ∃ g ∈ J, ∃ c : ℂ, c ≠ 0 ∧ u = c • (rho m k T).mulVec (g z))

variable {i v} {b : Vec n} (P : M.ConePresentation)

theorem zerosAt_filled_of_tensorBranches (hv : IntegralVec v) (hb : b ≠ 0)
    (h : V.TensorBranchesAt i v b) : ZerosAt (P.filled (V.orbitLocus i v)) b := by
  obtain ⟨F,J,hF,hJ,h⟩ := h
  let A (g : Vec n → Word r m k → ℂ) :=
    {z | ∀ s, Tensor.weight V.weight V.label s < 0 → (rho m k (F z).adjugate).mulVec (g z) s = 0}
  have he : ZerosAt (⋃ g ∈ J, A g) b :=
    ZerosAt.biUnion J A fun g hg => zerosAt_adjugate_test hF (hJ g hg)
  apply P.zerosAt_filled_of_test hb he
  filter_upwards [h] with z hz x a ha he
  obtain ⟨hd,T,ht,hstep,hsub,hcov⟩ := hz x a ha he
  have htest (u) (hu : u ∈ copies (V.Q i) (V.Q x) v) (g : Vec n → Word r m k → ℂ)
      (c : ℂ) (hc : c ≠ 0) (he : u = c • (rho m k T).mulVec (g z)) :
      Balanced V.weight V.label (V.H x x) u ↔ z ∈ A g :=
    balanced_iff_adjugate_of_twist (V.polarized x x (V.covers x)) hd ht hstep (integral_of_copy hv hu).real hc he
  rw [V.mem_orbitLocus_iff (V.covers x),mem_iUnion₂]
  constructor
  · rintro ⟨u,hu,hu'⟩
    obtain ⟨g,hg,c,hc,he⟩ := hcov u hu hu'
    exact ⟨g,hg,(htest u hu g c hc he).mp hu'⟩
  rintro ⟨g,hg,hg'⟩
  obtain ⟨u,hu,c,hc,he⟩ := hsub g hg
  exact ⟨u,hu,(htest u hu g c hc he).mpr hg'⟩

theorem isClosed_orbitLocus_of_tensorBranches (hs : M.SmoothOfDim d) (hv : IntegralVec v)
    (h : ∀ b ∈ P.boundary ∩ closure (M.coneOf (V.orbitLocus i v)), V.TensorBranchesAt i v b) :
    IsClosed (V.orbitLocus i v) :=
  (ProjectiveModel.PlotAnalyticSet.isClosed_iff_boundary (V.analytic_orbitLocus i hv) hs P).mpr
    fun b hb => V.zerosAt_filled_of_tensorBranches P hv hb.1.2 (h b hb)

end ZilberPink.Coordinates.Variation
