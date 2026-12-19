import ZilberPink.PeriodSheafAtypical
import ZilberPink.ABPDescent
import ZilberPink.AlgebraicLocalQuotient
import ZilberPink.ACURegular

/-!
# Reduced algebraic factorizations at one period level
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)

/-- Coordinate data for a regular map followed by a closed analytic
immersion. The two local extension equations are on the entire
target of the regular map. No smoothness of that target is assumed. -/
structure AlgebraicPeriodFactor (N : ProjectiveModel T m) where
  f : X → T
  regular : M.RegularInCharts N f
  embed : N.Points → DomainQuotient Γ (V.hodgeDomain z)
  closed : Topology.IsClosedEmbedding embed
  eq_map : ∀ x, embed (N.point (f x)) = V.hodgePeriodMap hΓ hs (M.point x)
  germs : ∀ t : T, ∃ (j : Fin m) (k : ℕ) (L : EmbeddingChart (embed (N.point t)) k)
    (g : Vec m → Vec k) (b : Vec k → Vec m),
    N.rep t j ≠ 0 ∧ AnalyticAt ℂ g (N.chart j t) ∧ AnalyticAt ℂ b (L.coord (embed (N.point t))) ∧
    ∀ᶠ u in 𝓝 (N.point t), g (N.chart j (N.value u)) = L.coord (embed u) ∧
      b (L.coord (embed u)) = N.chart j (N.value u)

namespace AlgebraicPeriodFactor

variable {V hs hΓ} (F : V.AlgebraicPeriodFactor hs hΓ N) (Y : Subvariety X)

theorem image_eq : V.domainPeriodImage hΓ (V.hodgeDomain z) Y = F.embed '' (N.point '' (F.f '' (Y : Set X))) := by
  rw [V.hodgePeriodImage_eq hΓ hs Y]
  ext u
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨_,⟨M.value x,hx,rfl⟩,rfl⟩,F.eq_map (M.value x)⟩
  rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
  exact ⟨M.point x,hx,(F.eq_map x).symm⟩

theorem closure_eq : V.periodClosure hΓ Y = F.embed '' (N.value ⁻¹' (F.regular.imageClosure Y : Set T)) := by
  rw [periodClosure,F.image_eq Y,F.regular.imageClosure_classical Y,F.closed.closure_image_eq]

end AlgebraicPeriodFactor
end
end ZilberPink.Coordinates.Variation
