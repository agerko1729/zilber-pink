import ZilberPink.PureVariations.Presentations
import ZilberPink.PureVariations.Subbundles
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Holomorphic sections on a classical variety

Use sections defined near points of the analytic base. Their derivatives
in flat coordinates are evaluated along holomorphic plots. One list of
Hodge indices works for the local holomorphic bases in all markings.
-/

namespace ZilberPink.Coordinates.PureVariations
open Function Set Filter TopologicalSpace LatticeSheaf
open scoped Topology
noncomputable section

variable {T : PlotSpace} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {S : ClassicalBase}

def PlotSpace.HolomorphicAt (T : PlotSpace) (f : T.space → E) (x : T.space) : Prop :=
  ∀ (d : ℕ) (g : Vec d → T.space), T.plot g → g 0 = x → AnalyticAt ℂ (f ∘ g) 0

theorem ClassicalBase.holomorphicAt_plotSpace (f : S.X → E) (x : S.X) :
    S.plotSpace.HolomorphicAt (f ∘ S.value) (S.point x) ↔ S.HolomorphicAt f x := Iff.rfl

theorem holomorphicAt_modelSpace (hs : M.Smooth) (f : X → E) (x : X) :
    (modelSpace M).HolomorphicAt (f ∘ M.value) (M.point x) ↔ M.GermAnalytic f x := by
  constructor
  · intro h
    obtain ⟨L⟩ := hs.2.exists_local_plot x
    exact ProjectiveModel.GermAnalytic.of_plot L (h _ (M.point ∘ L.g) L.plot L.center)
  rintro h d g hg he
  have he' : M.value (g 0) = x := congrArg M.value he
  exact (he'.symm ▸ h).plot (p := M.value ∘ g) hg

/-- Generation and Griffiths transversality for actual section germs
in arbitrary flat markings. Values away from the germ are immaterial. -/
structure Griffiths (D : FilteredLattice T) : Prop where
  generated : ∀ {U : Opens T.space} {r : ℕ} (P : Marking D.lattice.presheaf r U)
    (x : T.space), x ∈ U → ∀ p v, v ∈ markedStep D.F P x p →
      ∃ f : T.space → Vec r, T.HolomorphicAt f x ∧ f x = v ∧
        ∀ᶠ y in 𝓝 x, f y ∈ markedStep D.F P y p
  transverse : ∀ {U : Opens T.space} {r : ℕ} (P : Marking D.lattice.presheaf r U)
    (x : T.space), x ∈ U → ∀ (p : ℤ) (f : T.space → Vec r),
      T.HolomorphicAt f x → (∀ᶠ y in 𝓝 x, f y ∈ markedStep D.F P y p) →
      ∀ {d : ℕ} {g : Vec d → T.space}, T.plot g → g 0 = x →
        ∀ v, fderiv ℂ (f ∘ g) 0 v ∈ markedStep D.F P x (p - 1)

theorem griffiths_iff_on_base (hs : M.Smooth) (D : FilteredLattice (modelSpace M)) :
    Griffiths D ↔ HorizontalOnBase (M := M) D.F := by
  constructor
  · intro h U r P x hx
    constructor
    · intro p v hv
      obtain ⟨f, hf, he, hm⟩ := h.generated P (M.point x) hx p v hv
      exact ⟨f ∘ M.point, (holomorphicAt_modelSpace hs _ _).mp hf, he,
        (M.eventually_point_iff _ _).mp hm⟩
    intro p f hf hm d g hg he v
    exact h.transverse P (M.point x) hx p (f ∘ M.value) ((holomorphicAt_modelSpace hs _ _).mpr hf)
      ((M.eventually_point_iff _ _).mpr hm) (g := M.point ∘ g) hg he v
  intro h
  constructor
  · intro U r P x hx p v hv
    obtain ⟨f, hf, he, hm⟩ := (h P (M.value x) hx).generated p v hv
    exact ⟨f ∘ M.value, (holomorphicAt_modelSpace hs _ _).mpr hf, he,
      (M.eventually_point_iff _ _).mpr hm⟩
  intro U r P x hx p f hf hm d g hg he v
  exact (h P (M.value x) hx).transverse p (f ∘ M.point) ((holomorphicAt_modelSpace hs _ _).mp hf)
    ((M.eventually_point_iff _ _).mp hm) (g := M.value ∘ g) hg he v

/-- The usual section conditions give the same variations on the intrinsic base. -/
theorem isVariation_iff_sections (D : FilteredLattice S.plotSpace) :
    IsVariation D ↔
      (∀ x : S.plotSpace.space, ∃ (r : ℕ) (U : Opens S.plotSpace.space),
        x ∈ U ∧ Nonempty (ConstantOn D.lattice.presheaf r U)) ∧
      (∃ q : Forms D.lattice.presheaf, Flat q ∧ ∀ x, Polarizes D.weight (D.F x) (q x)) ∧
      Griffiths D := by
  revert D
  rw [S.presentation.plotSpace_eq]
  intro D
  have hs : S.presentation.M.Smooth := S.presentation.obj.smooth
  rw [griffiths_iff_on_base hs D]
  exact isVariation_iff_on_base hs D

/-- Common Hodge indices for the holomorphic bases in all flat markings. -/
def LocalBases (D : FilteredLattice T) (a : Fin r → ℤ) : Prop :=
  ∀ {U : Opens T.space} (P : Marking D.lattice.presheaf r U) (x : T.space), x ∈ U →
    ∃ (V : Opens T.space) (A : T.space → Mat r), x ∈ V ∧ V ≤ U ∧
      (∀ y ∈ V, (A y).det ≠ 0 ∧ (∀ j, T.HolomorphicAt (fun z => (A z).col j) y) ∧
        (∀ p, step a (A y) p = markedStep D.F P y p)) ∧
      (∀ {d : ℕ} {g : Vec d → T.space}, T.plot g → g 0 ∈ V →
        HorizontalFrame a (A ∘ g) (A ∘ g))

theorem Framed.localBases (L : Framed S.plotSpace r) : LocalBases L.D L.label := by
  revert L
  rw [S.presentation.plotSpace_eq]
  intro L U P x hx
  let M := S.presentation.M
  have hs : M.Smooth := S.presentation.obj.smooth
  obtain ⟨V, A, hv, hu, hA, ht⟩ := exists_base_frame hs (L.stalk hs) P (x := M.value x) hx
  refine ⟨V, A ∘ M.value, hv, hu, ?_, fun {_} {g} hg hx => ht (g := M.value ∘ g) hg hx⟩
  intro y hy
  obtain ⟨hd, ha, he⟩ := hA (M.value y) hy
  exact ⟨hd, fun j => (holomorphicAt_modelSpace hs _ _).mpr (ha j), he⟩

/-- The rank and indices work on the entire base. The holomorphic
basis is local and simultaneously presents all filtration steps. -/
theorem IsVariation.exists_localBases {D : FilteredLattice S.plotSpace} (h : IsVariation D) :
    ∃ (r : ℕ) (a : Fin r → ℤ), LocalSystem D.lattice.presheaf r ∧ LocalBases D a := by
  obtain ⟨r, L, rfl⟩ := (exists_framed D).mp h
  exact ⟨r, L.label, L.e.localSystem, L.localBases⟩

end
end ZilberPink.Coordinates.PureVariations

/-!
## Integral polarizations

On a connected base the set of values of a parallel pairing on
pairs of lattice vectors is constant. A single positive integer
clears the denominators at every point, even on a noncompact base.
-/

namespace ZilberPink.Coordinates.PureVariations

open Function Set Filter TopologicalSpace CategoryTheory Opposite LatticeSheaf
open scoped Topology TensorProduct
noncomputable section

variable {B : TopCat.{0}} {S : B.Presheaf AddCommGrpCat.{0}} {b : Forms S}

def IntegralPairing (b : Forms S) : Prop :=
  ∀ x (s t : S.stalk x), ∃ q : ℤ, b x (1 ⊗ₜ[ℤ] s) (1 ⊗ₜ[ℤ] t) = (q : ℂ)

private def values (b : Forms S) (x : B) : Set ℂ :=
  {c | ∃ s t : S.stalk x, b x (1 ⊗ₜ[ℤ] s) (1 ⊗ₜ[ℤ] t) = c}

private theorem values_in_chart {r : ℕ} {x : B} {U : Opens B} {P : Marking S r U}
    {h : x ∈ U} {Q : Matrix (Fin r) (Fin r) ℚ} (hq : Represents b P h Q) :
    values b x = {c | ∃ v u : Fiber r, pairing Q (fun i => (v i : ℂ)) (fun i => (u i : ℂ)) = c} := by
  have he (v u : Fiber r) : b x (1 ⊗ₜ[ℤ] P.fiber h v) (1 ⊗ₜ[ℤ] P.fiber h u) =
      pairing Q (fun i => (v i : ℂ)) (fun i => (u i : ℂ)) := by
    rw [← hq, coords_one, coords_one, matrixForm_apply]
  ext c
  constructor
  · rintro ⟨s, t, h'⟩
    obtain ⟨v, rfl⟩ := (P.fiber h).surjective s
    obtain ⟨u, rfl⟩ := (P.fiber h).surjective t
    exact ⟨v, u, (he v u).symm.trans h'⟩
  rintro ⟨v, u, h'⟩
  exact ⟨_, _, (he v u).trans h'⟩

def scalePairing (d : ℕ) (b : Forms S) : Forms S := fun x => (d : ℂ) • b x

theorem scale_apply (d : ℕ) (b : Forms S) (x : B) (v u : ComplexStalk S x) :
    scalePairing d b x v u = (d : ℂ) * b x v u := rfl

theorem Flat.scale (h : Flat b) (d : ℕ) : Flat (scalePairing d b) where
  rational x v u := by
    obtain ⟨q, hq⟩ := h.rational x v u
    exact ⟨d * q, by rw [scale_apply, hq, Rat.cast_mul, Rat.cast_natCast]⟩
  parallel U s t x hx := by
    filter_upwards [h.parallel U s t x hx] with y hy h'
    rw [scale_apply, scale_apply, hy h']

theorem Polarizes.scale {w : ℤ} {x : B} {F : ℤ → Submodule ℂ (ComplexStalk S x)}
    (h : Polarizes w F (b x)) {d : ℕ} (hd : 0 < d) : Polarizes w F (scalePairing d b x) where
  antitone := h.antitone
  exhaustive := h.exhaustive
  separated := h.separated
  complementary := h.complementary
  nondegenerate := fun v hv => h.nondegenerate v fun u =>
    (mul_eq_zero.mp (hv u)).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
  parity v u := by rw [scale_apply, scale_apply, h.parity v u, mul_left_comm]
  isotropic p v u hv hu := by rw [scale_apply, h.isotropic p v u hv hu, mul_zero]
  positive p v hv hu hn := by
    rw [scale_apply, mul_left_comm, Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero,
      Complex.natCast_re]
    exact mul_pos (Nat.cast_pos.mpr hd) (h.positive p v hv hu hn)

theorem Flat.integral_scale [PreconnectedSpace B] [Nonempty B] {r : ℕ}
    (hb : Flat b) (hs : LocalSystem S r) : ∃ d : ℕ, 0 < d ∧ IntegralPairing (scalePairing d b) := by
  obtain ⟨e, Q, he⟩ := hb.frames hs
  have hc : IsLocallyConstant (values b) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [(e.U x).isOpen.mem_nhds (e.covers x)] with y hy
    exact (values_in_chart (he x y hy)).trans (values_in_chart (he x x (e.covers x))).symm
  let z := Classical.choice (inferInstance : Nonempty B)
  let M := Q z
  have hd (i j : Fin r) : (M.den : ℂ) * (M i j : ℂ) = M.num i j := by
    have h := (div_eq_iff (Nat.cast_ne_zero.mpr M.den_ne_zero)).mp (M.num_div_den i j)
    rw [mul_comm]
    exact_mod_cast h.symm
  refine ⟨M.den, Nat.pos_of_ne_zero M.den_ne_zero, fun x s t => ?_⟩
  have h : b x (1 ⊗ₜ[ℤ] s) (1 ⊗ₜ[ℤ] t) ∈ values b x := ⟨s, t, rfl⟩
  rw [hc.apply_eq_of_preconnectedSpace x z, values_in_chart (he z z (e.covers z))] at h
  obtain ⟨v, u, h⟩ := h
  refine ⟨∑ i, ∑ j, M.num i j * v i * u j, ?_⟩
  rw [scale_apply, ← h]
  change (M.den : ℂ) * pairing M _ _ = _
  simp only [pairing, Finset.mul_sum, ← mul_assoc, hd, Int.cast_sum, Int.cast_mul]

/-- Polarizability over the rationals also gives an integral polarization.
No unimodularity of its matrix is asserted. -/
theorem IsVariation.integral {Y : ClassicalBase} {D : FilteredLattice Y.plotSpace}
    (h : IsVariation D) :
    ∃ b : Forms D.lattice.presheaf, Flat b ∧ IntegralPairing b ∧
      ∀ x, Polarizes D.weight (D.F x) (b x) := by
  have hc : PathConnectedSpace Y.plotSpace.space := by
    rw [Y.presentation.plotSpace_eq]
    exact Y.presentation.M.pathConnected_points
  letI := hc
  obtain ⟨r, hr⟩ := h.exists_rank
  obtain ⟨b, hb, hp⟩ := h.polarizable
  obtain ⟨d, hd, hi⟩ := hb.integral_scale hr
  exact ⟨scalePairing d b, hb.scale d, hi, fun x => (hp x).scale hd⟩

/-- The integral form and holomorphic section germs on the base give
exactly the same inputs. -/
theorem isVariation_iff_integral {Y : ClassicalBase} (D : FilteredLattice Y.plotSpace) :
    IsVariation D ↔
      (∀ x : Y.plotSpace.space, ∃ (r : ℕ) (U : Opens Y.plotSpace.space),
        x ∈ U ∧ Nonempty (ConstantOn D.lattice.presheaf r U)) ∧
      (∃ b : Forms D.lattice.presheaf, Flat b ∧ IntegralPairing b ∧
        ∀ x, Polarizes D.weight (D.F x) (b x)) ∧
      Griffiths D := by
  refine ⟨fun h => ⟨h.locallyFree, h.integral, ((isVariation_iff_sections D).mp h).2.2⟩, ?_⟩
  rintro ⟨hl, ⟨b, hb, _, hp⟩, hg⟩
  exact (isVariation_iff_sections D).mpr ⟨hl, ⟨b, hb, hp⟩, hg⟩

end
end ZilberPink.Coordinates.PureVariations
