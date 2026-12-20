import ZilberPink.PermutedCentroidSection
import ZilberPink.PermutedSpinSix

/-!
# A rational linear system and determinant test for the rank-six trace theorem
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

local notation "η" => algebraMap ℚ ℂ

/-- The columns of the integral structure matrix reshaped as endomorphisms. -/
def bracketColumn (i : Fin D.s) : Square D.s ℚ :=
  (EndHodge.unpack (D.E.structureMatrix.col i)).map (Int.castRingHom ℚ)

theorem bracketColumn_cast (i : Fin D.s) :
    (bracketColumn D i).map η = D.E.adjointMap ℂ (Pi.single i 1) := by
  change _ = EndHodge.unpack ((D.E.structureMatrix.map (Int.castRingHom ℂ)).mulVec _)
  rw [Matrix.mulVec_single_one]
  ext j k
  change η (D.E.structureMatrix (Segre.index j k) i : ℚ) = (D.E.structureMatrix (Segre.index j k) i : ℂ)
  exact map_intCast η _

theorem centroid_columns (T : Mat D.s) :
    Centroid D T ↔ ∀ i, Commute T ((bracketColumn D i).map η) := by
  simp only [bracketColumn_cast]
  refine ⟨fun h _ => h _,fun h v => ?_⟩
  let f := (LinearMap.mulLeft ℂ T).comp (D.E.adjointMap ℂ)
  let g := (LinearMap.mulRight ℂ T).comp (D.E.adjointMap ℂ)
  have he : f = g := by
    apply (Pi.basisFun ℂ (Fin D.s)).ext
    intro i
    rw [Pi.basisFun_apply]
    exact (h i).eq
  exact DFunLike.congr_fun he v

def LinearTest (B : Square D.s ℚ) : Prop :=
  (∀ i, Commute B (bracketColumn D i)) ∧ ∀ q : ℚ, B ≠ q • 1

theorem cast_scalar (q : ℚ) : (q • (1 : Square r ℚ)).map η = (q:ℂ) • 1 := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem linearTest_iff (hs : 0 < D.s) (B : Square D.s ℚ) :
    LinearTest D B ↔ Separator D (B.map η) := by
  have hi : Injective (fun T : Square D.s ℚ => T.map η) := by
    intro T S he
    exact Matrix.ext fun i j => (algebraMap ℚ ℂ).injective (congrFun (congrFun he i) j)
  have ht : ∀ i, Commute B (bracketColumn D i) ↔ Commute (B.map η) ((bracketColumn D i).map η) := by
    intro i
    change B * _ = _ * B ↔ _ * _ = _ * _
    rw [←Matrix.map_mul,←Matrix.map_mul]
    exact hi.eq_iff.symm
  have hr : RatMat (B.map η) := by
    intro σ
    ext i j
    exact map_ratCast σ (B i j)
  rw [LinearTest,Separator,centroid_columns]
  simp only [←ht,hr,true_and]
  refine and_congr Iff.rfl ⟨fun h c he => ?_,fun h q he => ?_⟩
  · let i : Fin D.s := ⟨0,hs⟩
    have hc : (B i i : ℂ) = c := by simpa using congrArg (fun T => T i i) he
    exact h (B i i) (hi (he.trans (by dsimp only; rw [cast_scalar,hc])))
  exact h (q:ℂ) (by rw [he,cast_scalar])

theorem exists_linearTest (hs : D.s = 6) : ∃ B, LinearTest D B := by
  obtain ⟨T,h⟩ := exists_separator D hs
  choose A hA using fun i j => rational_of_fixed fun σ => congrFun (congrFun (h.1 σ) i) j
  exact ⟨Matrix.of A,(linearTest_iff D (by omega) _).mpr (by rwa [show (Matrix.of A).map η = T from Matrix.ext hA])⟩

theorem LinearTest.split {B : Square D.s ℚ} (h : LinearTest D B) (hs : D.s = 6) :
    (∃ q : ℚ, (B - q • 1).det = 0) ↔ ∃ K, IsAtom K ∧ Defined (D.idealCoordinates K) := by
  have hB := (linearTest_iff D (by omega) _).mp h
  rw [← no_multiplier_iff D hs,← hB.root_iff hs]
  refine exists_congr fun q => ?_
  have he : (B.map η - (q:ℂ) • 1).det = η (B - q • 1).det := by
    rw [RingHom.map_det,←cast_scalar]
    change _ = ((B - q • 1).map η).det
    rw [Matrix.map_sub _ (map_sub η)]
  rw [he,map_eq_zero]

open PlaneVariation Infinitesimal PathCover ScottMotion Infinitesimal.Equations.Filtered
open scoped Matrix.Norms.Frobenius

theorem LinearTest.spectra {B : Square D.s ℚ} (h : LinearTest D B) (hs : D.s = 6)
    {q : ℚ} (he : (B - q • 1).det = 0) {A : ℂ → Mat r}
    (C : Realization V A) (hA : LogarithmicEnds P A) : IntegralSpectra P A := by
  obtain ⟨K,hK,hg⟩ := (LinearTest.split D h hs).mp ⟨q,he⟩
  exact integral_spectra_six D K hs hK hg C hA

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
