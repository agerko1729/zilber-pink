import ZilberPink.GaugeFamilySeparated
import ZilberPink.SeparatedSpectrumTest
import ZilberPink.TangentMotionCriterion

/-!
# Testing the polynomial correction at separated bare coefficients
-/

/-!
## Quantitative separation under projection to distinct coordinates
-/

namespace ZilberPink.Separation

open Filter Function MvPolynomial Fuchsian.Infinitesimal.Equations Coordinates
noncomputable section

variable {d n k : ℕ} {i : Fin d → Fin n} {L : Type} [Field L] [NumberField L]

theorem height_rename (hi : Injective i) (p : MvPolynomial (Fin d) L) :
    Height.logHeight (affineTuple (rename i p)) = Height.logHeight (affineTuple p) := by
  let f : ↥p.support → ↥(rename i p).support := fun x =>
    ⟨Finsupp.mapDomain i x.val,by rw [support_rename_of_injective hi];exact Finset.mem_image_of_mem _ x.property⟩
  have hf : Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (Finsupp.mapDomain_injective hi (congrArg Subtype.val h)),?_⟩
    rintro ⟨x,hx⟩
    rw [support_rename_of_injective hi] at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨y,hy⟩,rfl⟩
  let e := Equiv.optionCongr (Equiv.ofBijective f hf)
  have he : affineTuple (rename i p) ∘ e = affineTuple p := by
    funext t
    cases t with
    | none => rfl
    | some x => exact coeff_rename_mapDomain _ hi p x.val
  rw [← he,Height.logHeight_comp_equiv]

theorem rename_affineTests (hi : Injective i) {p : MvPolynomial (Fin d) ℂ} (hp : p ∈ affineTests d k) :
    rename i p ∈ affineTests n k := by
  obtain ⟨K,hK,hF,σ,q,hq,hr,hc,rfl⟩ := hp
  letI := hK
  letI := hF
  exact ⟨K,hK,hF,σ,rename i q,(totalDegree_rename_le _ _).trans hq,hr,
    (height_rename hi q).trans_le hc,by rw [map_rename]⟩

theorem SeparatedOn.coordinates {S : Set (Vec n)} {u : Vec n} (hu : SeparatedOn S u)
    (hi : Injective i) : SeparatedOn (parameterClosure (u ∘ i)) (u ∘ i) := by
  obtain ⟨hs,c,hc⟩ := hu
  refine ⟨fun _ _ h => h,c,hc.mono fun k hk p hp => ?_⟩
  rintro ⟨y,hy,he⟩
  have ha : ∀ j, IsAlgebraic ℚ (p.coeff j) := by
    obtain ⟨K,hK,hF,σ,q,_,_,_,rfl⟩ := hp
    letI := hK
    letI := hF
    exact Chow.algebraic_numberField_map σ q
  have hh : eval u (rename i p) ≠ 0 := by
    rw [eval_rename]
    exact fun h => he (hy _ ha h)
  simpa only [eval_rename] using hk _ (rename_affineTests hi hp) ⟨u,hs,hh⟩

end
end ZilberPink.Separation

/-!
## The separated equations have quantitatively separated ordered punctures
-/

namespace ZilberPink.ScottMotion.SeparatedSpectrum

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open Energy.Characters LogDegree ArithmeticKernel FrameTuple FreeCoordinates GaugeFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {P Q : Finset ℂ} {x : punctured P}
    {V : Variation (model P) r} {A : ℂ → Mat r}
    {d : Fin r → ℤ} {W : Slots d l → Ring h} {s : Fin l → Fin h} {u : Vec h}

open TubeModel

theorem Eligible.ordered {b : ℕ} {a : Vec (size d l b 0)} (he : Eligible V x d l b a) :
    Separation.SeparatedOn (parameterClosure (polesOf d l b 0 a)) (polesOf d l b 0 a) := by
  have hj : Injective (poleSlot d l b) := fun i j h => he.distinct (congrArg a h)
  exact he.separated.coordinates hj

def PunctureTest : Prop :=
  ∀ (P : Finset ℂ), 0 ∈ P → 1 ∈ P → ¬ RankBound P 1 →
    ∀ (l : ℕ) (u : Vec l), Injective u → Finset.univ.image u = P →
      Separation.SeparatedOn (parameterClosure u) u → OmissionTest P

theorem integral_iff_punctures : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ PunctureTest := by
  constructor
  · intro h
    have hh := traceTest_iff_integral.mpr h
    exact ⟨hh.isolatedPoles,fun P _ _ _ _ _ _ _ _ => traceTest_iff_all.mp hh P⟩
  rintro ⟨hi,h⟩
  apply integral_iff_separated.mpr
  refine ⟨hi,?_⟩
  intro P r V x d l b a he
  have hh := h P he.zero_mem he.one_mem he.rank l _ he.distinct he.poles he.ordered
  exact (omitsDisks_iff_spectra he.realized.some he.normal.fitted.logarithmicEnds
    (analytic_image he.normal)).mp (hh.omits V x)

end
end ZilberPink.ScottMotion.SeparatedSpectrum

/-! ## The polynomial correction -/

namespace ZilberPink.ScottMotion.SeparatedSpectrum

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open Energy.Characters LogDegree ArithmeticKernel FrameTuple FreeCoordinates GaugeFamily
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {P Q : Finset ℂ} {x : punctured P}
    {V : Variation (model P) r} {A : ℂ → Mat r}
    {d : Fin r → ℤ} {W : Slots d l → Ring h} {s : Fin l → Fin h} {u : Vec h}

open TubeModel Separation

private theorem slot_injective (d : Fin r → ℤ) (l : ℕ) : Injective (Filtered.slot d l) := by
  intro i j he
  apply (Fintype.equivFin (BareIndex d l)).symm.injective
  unfold Filtered.slot at he
  generalize (Fintype.equivFin (BareIndex d l)).symm i = a at he ⊢
  generalize (Fintype.equivFin (BareIndex d l)).symm j = b at he ⊢
  cases a <;> cases b <;> simp_all

def SeparatedEquation (w : Equations.Space d l) : Prop :=
  SeparatedOn (parameterClosure (coefficientTuple w)) (coefficientTuple w)

theorem Eligible.bare {b : ℕ} {a : Vec (size d l b 0)} (he : Eligible V x d l b a) :
    SeparatedEquation (basis (primary d l b 0) a) := by
  let π := fun i : Slots d l => Fintype.equivFin (Packet d l (count r b 0)) (.inl i)
  have hp : Injective π := (Fintype.equivFin _).injective.comp Sum.inl_injective
  unfold SeparatedEquation
  rw [basis_primary]
  exact he.separated.coordinates (hp.comp (slot_injective d l))

/-- Only denominator and numerator coordinates occur in the
arithmetic tangent and its separation requirement. -/
def TangentTest : Prop :=
  ∀ (P : Finset ℂ), 0 ∈ P → 1 ∈ P → ¬ RankBound P 1 →
    ∀ (u : Vec P.card), Injective u → Finset.univ.image u = P →
    SeparatedOn (parameterClosure u) u →
    ∀ (r : ℕ) (V : Variation (model P) r) (x : punctured P),
    IsAlgebraic ℚ x.val → V.weight = 0 → V.FullMonodromyLie (smooth P) (ClosedFamily.mark x) →
    V.monodromyDimension (ClosedFamily.mark x) = r →
    ∀ (d : Fin r → ℤ) (w : Equations.Space d P.card), SeparatedEquation w →
    Nonempty (Realization V (fun t => system d P.card (w,t))) →
    scalarPart w = polePolynomial P → NormalSplit P (fun t => system d P.card (w,t)) d → SolvableTangents P w

theorem TangentTest.test (ht : TangentTest) : Test := by
  intro P r V x d l b a he
  have hc : l = P.card := by
    have h := congrArg Finset.card he.poles
    rwa [Finset.card_image_of_injective _ he.distinct,Finset.card_univ,Fintype.card_fin] at h
  subst l
  let w := basis (primary d P.card b 0) a
  have hs := ht P he.zero_mem he.one_mem he.rank _ he.distinct he.poles he.ordered
    r V x he.ordinary he.weight he.full he.dimension d w he.bare he.realized he.denominator he.normal
  exact (integralSpectra_iff_solvable (w:=w) he.realized.some he.denominator he.normal).mpr hs

theorem integral_iff_tangent : IntegralConjugateTraces ↔ AlgebraicIsolatedPoles ∧ TangentTest := by
  constructor
  · intro h
    refine ⟨(traceTest_iff_integral.mpr h).isolatedPoles,?_⟩
    intro P _ _ _ _ _ _ _ r V _ _ _ _ _ d w _ hR hD hn
    exact infinitesimalTest_iff_integral.mpr h P r d w V hR hD hn
  exact fun ⟨hi,ht⟩ => integral_iff_separated.mpr ⟨hi,ht.test⟩

end
end ZilberPink.ScottMotion.SeparatedSpectrum
