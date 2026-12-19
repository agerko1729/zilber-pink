import ZilberPink.GOCoordinates
import ZilberPink.GOMonodromy
import ZilberPink.FMEquivalence
import ZilberPink.ClosedFullDomain
import ZilberPink.FullDomain

/-!
# Variations extending across a compactification

The extension hypothesis specifies a smooth compact model,
an open inclusion and a variation on the entire model whose
pullback agrees in the given markings. It does not assert that
a variation with singular boundary behavior has such an extension.
-/

namespace ZilberPink.Coordinates.Variation

open Set Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

/-- Restrict a marked variation to a Zariski open. -/
def restrictOpen {U : Set X} (ho : IsOpen U) : Variation (M.restrictOpen ho) r :=
  V.pullback (M.sameCoordinates_restrictOpen ho).regular

/-- Equality with a pullback on a Zariski open in a smooth
compact model, with the induced classical topology. -/
def HasCompactExtension : Prop :=
  ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ)
    (N : ProjectiveModel T m) (W : Variation N r) (f : X → T) (hf : M.RegularInCharts N f),
    N.Smooth ∧ N.ClassicallyCompact ∧ IsOpen (range f) ∧ IsEmbedding hf.onPoints ∧ V = W.pullback hf

variable [IrreducibleSpace X]

theorem hasCompactExtension_compact (hs : M.Smooth) (hk : M.ClassicallyCompact) : V.HasCompactExtension := by
  have hi : M.SameCoordinates M id := fun _ => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  exact ⟨X, inferInstance, inferInstance, n, M, V, id, hi.regular, hs, hk, by simp,
    hi.isEmbedding_points, rfl⟩

theorem hasCompactExtension_restrictOpen (hs : M.Smooth) (hk : M.ClassicallyCompact) {U : Set X}
    (ho : IsOpen U) : (V.restrictOpen ho).HasCompactExtension :=
  ⟨X, inferInstance, inferInstance, n, M, V, Subtype.val, (M.sameCoordinates_restrictOpen ho).regular,
    hs, hk, by rwa [Subtype.range_coe], (M.sameCoordinates_restrictOpen ho).isEmbedding_points, rfl⟩

variable (hs : M.Smooth) (he : V.HasCompactExtension) {x z : X} {v : Vec r}
    {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)

include he

omit [IrreducibleSpace X] in
theorem transport_hodgeComponent_of_extension (hv : V.FiniteMonodromyOrbit z v)
    (γ : Path (M.point z) (M.point x)) (p : ℤ) :
    (V.transportChange γ).l.mulVec (hodgeComponent V.label (V.H z z) v p) =
      hodgeComponent V.label (V.H x x) ((V.transportChange γ).l.mulVec v) p := by
  obtain ⟨T, _, _, m, N, W, f, hf, ht, hk, ho, hi, rfl⟩ := he
  exact W.transport_hodgeComponent_open hf ht ho hi hk hv γ p

omit [IrreducibleSpace X] in
theorem near_constant_hodgeComponent_of_extension (hv : V.FiniteMonodromyOrbit z v) (p : ℤ) :
    M.Near z fun y => hodgeComponent V.label (V.H z y) v p = hodgeComponent V.label (V.H z z) v p := by
  obtain ⟨T, _, _, m, N, W, f, hf, ht, hk, ho, hi, rfl⟩ := he
  exact hf.preimage_near (W.near_constant_hodgeComponent ht hk ((W.finiteOrbit_pullback_iff hf ht ho hi v).mp hv) p)

omit [IrreducibleSpace X] in
theorem finiteOrbit_hodgeComponent_of_extension (hv : V.FiniteMonodromyOrbit z v) (p : ℤ) :
    V.FiniteMonodromyOrbit z (hodgeComponent V.label (V.H z z) v p) := by
  obtain ⟨T, _, _, m, N, W, f, hf, ht, hk, ho, hi, rfl⟩ := he
  exact W.finiteOrbit_hodgeComponent_open hf ht ho hi hk hv p

theorem period_zero_iff_finite_monodromy_of_extension (z : X) :
    V.data.p (whole X) = 0 ↔ (V.monodromyGroup z : Set (RationalChange r)).Finite := by
  obtain ⟨T, _, _, m, N, W, f, hf, ht, hk, ho, hi, rfl⟩ := he
  have hd := hf.denseRange_of_points (hf.denseRange_onPoints ho)
  rw [W.pullback_monodromyGroup_eq hf ht ho hi z, W.pullback_period hf ht, hf.imageClosure_whole hd]
  exact W.period_zero_iff_finite_monodromy ht hk (f z)

include hs hl

theorem domainGeometry_of_extension : V.DomainGeometry hΓ := by
  obtain ⟨T, _, _, m, N, W, f, hf, ht, hk, ho, hi, rfl⟩ := he
  exact W.domainGeometry_open hf ht ho hi hk hs hΓ hl

theorem domainConclusion_of_extension (h : V.FiniteOptima) : V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_of_finiteOptima hs hΓ (V.domainGeometry_of_extension hs he hΓ hl) h

theorem dense_domainPeriodImage_of_extension (hp : V.data.p (whole X) = V.data.a (whole X)) :
    closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ := by
  obtain ⟨T, _, _, m, N, W, f, hf, ht, hk, ho, hi, rfl⟩ := he
  have hd := hf.denseRange_onPoints ho
  have hd' := hf.denseRange_of_points hd
  have hΓ' : W.monodromyGroup (f z) ≤ Γ := (W.pullback_monodromyGroup_eq hf ht ho hi z) ▸ hΓ
  have hl' := (W.pullback_domainLevel_iff hf ht hs hd' z Γ).mp hl
  rw [W.pullback_period hf ht, (W.pullback_ranks hf ht (whole X)).2, hf.imageClosure_whole hd'] at hp
  rw [W.pullback_hodgeDomain hf ht hs hd' z, W.pullback_domainPeriodImage_closure hf ht hΓ' hΓ hd,
    W.full_domainPeriodImage_compact ht hΓ' hl' hk hp, closure_univ]
  rfl

/-- Full period rank gives both conclusions on the open base.
The period image itself need only be dense in the domain. -/
theorem domainConclusion_full_of_extension (hp : V.data.p (whole X) = V.data.a (whole X)) :
    V.chosenImageNumerical hΓ = ∅ ∧
      locus (V.chosenCombined hΓ (V.hodgeSingular hΓ)) = V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ∧
      V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.domainConclusion_full_of_dense hs hΓ hl hp (V.dense_domainPeriodImage_of_extension hs he hΓ hl hp)
    (V.domainGeometry_of_extension hs he hΓ hl).2.1

end ZilberPink.Coordinates.Variation
