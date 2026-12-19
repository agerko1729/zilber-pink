import ZilberPink.SubperiodGeneric
import ZilberPink.SubperiodDimension

/-!
# Computing the period defect from regular complex-analytic germs
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

/-- Witness the two complex dimensions by regular germs. The period
witness must be attained, and regularity is taken in the classical closure. -/
def GeometricDefect (Y : Subvariety X) (δ : ℤ) : Prop :=
  ∃ x : X, V.GenericByPaths Y x ∧ ∃ (a p : ℕ),
    V.RegularOrbit x a ∧
    (∃ y ∈ V.domainPeriodImage hΓ (V.hodgeDomain z) Y,
      Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)) y p) ∧ δ = (a : ℤ) - p

theorem geometricDefect_iff (Y : Subvariety X) (δ : ℤ) :
    V.GeometricDefect hΓ Y δ ↔ δ = V.data.δ Y := by
  have hp : 0 ≤ V.data.p Y := Int.natCast_nonneg _
  have ha : 0 ≤ V.data.a Y := hp.trans (V.period_le_domain Y)
  have he : ((V.data.a Y).toNat : ℤ) - (V.data.p Y).toNat = V.data.δ Y := by
    rw [Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hp]
    rfl
  constructor
  · rintro ⟨x,hx,a,p,hr,⟨y,_,hy⟩,rfl⟩
    rw [(V.regularOrbit_iff hs hx a).mp hr,V.subperiod_dimension hs hΓ hl Y hy,he]
  rintro rfl
  obtain ⟨x,hx⟩ := V.exists_genericByPaths_smooth hs (Z := Y)
  have hn : (V.domainPeriodImage hΓ (V.hodgeDomain z) Y).Nonempty := by
    rw [V.hodgePeriodImage_eq hΓ hs]
    exact ⟨_,M.point x,hx.1,rfl⟩
  have hd := V.dense_subperiod_regular hs hΓ hl Y
  dsimp only at hd
  have hne : (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) Y)).Nonempty := hn.mono subset_closure
  rw [← hd,closure_nonempty_iff] at hne
  obtain ⟨y,hy,hr⟩ := hne
  exact ⟨x,hx,_,_,(V.regularOrbit_iff hs hx _).mpr rfl,⟨y,hy,hr⟩,he.symm⟩
end
end ZilberPink.Coordinates.Variation
