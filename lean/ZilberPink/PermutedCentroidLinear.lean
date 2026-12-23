import ZilberPink.PermutedCentroid
import ZilberPink.PermutedBlocksQuadratic
import ZilberPink.PermutedSpinSix

/-!
# A rational linear system and determinant test for the rank-six trace theorem
-/

/-!
## Galois invariance of the eigenvalue on a rational simple ideal
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

def RatMat (B : Mat r) : Prop := ∀ σ : ℂ ≃+* ℂ, B.map σ = B

variable {D J} {B : Mat D.s}

theorem RatMat.act {A : Mat r} (hr : RatMat A) {v : Vec r} {c : ℂ} (hv : A.mulVec v = c • v)
    (σ : ℂ ≃+* ℂ) : A.mulVec (σ ∘ v) = (σ c) • (σ ∘ v) := by
  rw [←hr σ,map_apply_vec,hv]
  funext i
  exact map_mul σ _ _

theorem Centroid.rat_scalar (hB : Centroid D B) (hr : RatMat B)
    (hJ : IsAtom J) (h : Defined (D.idealCoordinates J)) :
    ∃ c : ℚ, ∀ u ∈ D.idealCoordinates J, B.mulVec u = (c:ℂ) • u := by
  obtain ⟨c,hc⟩ := hB.scalar_on_atom hJ
  obtain ⟨v,hv,hn⟩ := atom_nonzero hJ
  have he (σ : ℂ ≃+* ℂ) : σ c = c := by
    have hk : σ ∘ v ≠ 0 := by
      intro hh
      exact hn (funext fun i => σ.injective ((congrFun hh i).trans (map_zero σ).symm))
    exact smul_left_injective ℂ hk ((hr.act (hc _ hv) σ).symm.trans (hc _ (h σ _ hv)))
  obtain ⟨q,rfl⟩ := rational_of_fixed he
  exact ⟨q,hc⟩

theorem Multiplier.rat (M : Multiplier D) : RatMat M.B := by
  intro σ
  ext i j
  obtain ⟨q,hq⟩ := M.rational i j
  change σ (M.B i j) = M.B i j
  rw [←hq,map_ratCast]

theorem Multiplier.no_eigen (M : Multiplier D) {u : Vec D.s} (hu : u ≠ 0) (q : ℚ) :
    M.B.mulVec u ≠ (q:ℂ) • u := by
  intro he
  have hp : (q:ℂ)^2 • u = (M.d:ℂ) • u := by
    rw [pow_two,←smul_smul,←he,←mulVec_smul,←he,mulVec_mulVec,M.sq,smul_mulVec,one_mulVec]
  have ht := smul_left_injective ℂ hu hp
  exact M.nonsquare q (by exact_mod_cast ht)

theorem Multiplier.not_defined (M : Multiplier D) (hJ : IsAtom J) : ¬ Defined (D.idealCoordinates J) := by
  intro h
  obtain ⟨c,hc⟩ := (show Centroid D M.B from M.centroid).rat_scalar M.rat hJ h
  obtain ⟨v,hv,hn⟩ := atom_nonzero hJ
  exact M.no_eigen hn c (hc _ hv)

variable (D) in
theorem no_multiplier_iff (hs : D.s = 6) :
    ¬ Nonempty (Multiplier D) ↔ ∃ K, IsAtom K ∧ Defined (D.idealCoordinates K) := by
  refine ⟨(split_or_multiplier D hs).resolve_right,?_⟩
  rintro ⟨J,hJ,h⟩ ⟨M⟩
  exact M.not_defined hJ h

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Detecting a rank-six splitting by one rational characteristic root
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

def Separator (T : Mat D.s) : Prop :=
  RatMat T ∧ Centroid D T ∧ ∀ c : ℂ, T ≠ c • 1

variable {D J} {T : Mat D.s}

theorem Separator.separates (h : Separator D T) {a b : ℂ}
    (ha : ∀ u ∈ D.idealCoordinates J, T.mulVec u = a • u)
    (hb : ∀ u ∈ D.idealCoordinates J.killingCompl, T.mulVec u = b • u) : a ≠ b := by
  rintro rfl
  exact h.2.2 a (ext_ideal D J (fun u hu => by rw [ha _ hu,smul_mulVec,one_mulVec])
    (fun u hu => by rw [hb _ hu,smul_mulVec,one_mulVec]))

theorem Separator.defined_of_scalar (h : Separator D T) (hs : D.s = 6) (hJ : IsAtom J) {q : ℚ}
    (ha : ∀ u ∈ D.idealCoordinates J, T.mulVec u = (q:ℂ) • u) : Defined (D.idealCoordinates J) := by
  obtain ⟨b,hb⟩ := h.2.1.scalar_on_atom (compl_atom D J hs hJ)
  intro σ
  rcases takes_or D J hJ σ with h₁|h₁
  · exact h₁
  exfalso
  obtain ⟨v,hv,hn⟩ := atom_nonzero hJ
  have hk : σ ∘ v ≠ 0 := by
    intro hh
    exact hn (funext fun i => σ.injective ((congrFun hh i).trans (map_zero σ).symm))
  have he := h.1.act (ha _ hv) σ
  rw [map_ratCast,hb _ (h₁ _ hv)] at he
  exact h.separates ha hb (smul_left_injective ℂ hk he.symm)

theorem Separator.det_zero (h : Separator D T) (hs : D.s = 6) {q : ℚ}
    (he : (T - (q:ℂ) • 1).det = 0) : ∃ K, IsAtom K ∧ Defined (D.idealCoordinates K) := by
  obtain ⟨J,hJ⟩ := exists_atom D (by omega)
  have hK := compl_atom D J hs hJ
  obtain ⟨a,ha⟩ := h.2.1.scalar_on_atom hJ
  obtain ⟨b,hb⟩ := h.2.1.scalar_on_atom hK
  by_cases ea : a = (q:ℂ)
  · exact ⟨J,hJ,h.defined_of_scalar hs hJ (ea ▸ ha)⟩
  by_cases eb : b = (q:ℂ)
  · exact ⟨J.killingCompl,hK,h.defined_of_scalar hs hK (eb ▸ hb)⟩
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have ht : v ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
    rw [ideal_sup_complement]; trivial
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp ht
  rw [mulVec_add] at hz
  simp only [sub_mulVec,smul_mulVec,one_mulVec,ha _ hu,hb _ hw,←sub_smul] at hz
  have hn : (a-(q:ℂ)) • u ∈ D.idealCoordinates J ⊓ D.idealCoordinates J.killingCompl := by
    refine ⟨(D.idealCoordinates J).smul_mem _ hu,?_⟩
    rw [eq_neg_of_add_eq_zero_left hz]
    exact (D.idealCoordinates J.killingCompl).neg_mem ((D.idealCoordinates J.killingCompl).smul_mem _ hw)
  rw [(coordinates_compl D J).inf_eq_bot,Submodule.mem_bot] at hn
  rw [hn,zero_add] at hz
  have h₁ := (smul_eq_zero.mp hn).resolve_left (sub_ne_zero.mpr ea)
  have h₂ := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr eb)
  exact (hv (by rw [h₁,h₂,zero_add])).elim

theorem Separator.root_iff (h : Separator D T) (hs : D.s = 6) :
    (∃ q : ℚ, (T - (q:ℂ) • 1).det = 0) ↔ ¬ Nonempty (Multiplier D) := by
  rw [no_multiplier_iff D hs]
  refine ⟨fun ⟨_,he⟩ => h.det_zero hs he,?_⟩
  rintro ⟨J,hJ,hg⟩
  obtain ⟨q,hq⟩ := h.2.1.rat_scalar h.1 hJ hg
  obtain ⟨v,hv,hv'⟩ := atom_nonzero hJ
  refine ⟨q,Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv',?_⟩⟩
  rw [sub_mulVec,smul_mulVec,one_mulVec,hq _ hv,sub_self]

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Nonscalar rational elements of the centroid in moving rank six
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

variable {D J} {A : Mat D.s}

theorem Signs.nonscalar (h : Signs D J A) (hs : D.s = 6) (hJ : IsAtom J) (c : ℂ) :
    A ≠ c • 1 := by
  intro he
  obtain ⟨u,hu,hu'⟩ := atom_nonzero hJ
  obtain ⟨v,hv,hv'⟩ := atom_nonzero (compl_atom D J hs hJ)
  have ha := h.1 _ hu
  have hb := h.2 _ hv
  rw [he,smul_mulVec,one_mulVec] at ha hb
  have ha' : c = 1 := smul_left_injective ℂ hu' (ha.trans (one_smul ℂ u).symm)
  have hb' : c = -1 := smul_left_injective ℂ hv' (hb.trans (neg_one_smul ℂ v).symm)
  rw [ha'] at hb'
  norm_num at hb'

theorem Signs.rat (h : Signs D J A) (hr : Defined (D.idealCoordinates J)) : RatMat A := by
  intro σ
  have he (v : Vec D.s) : (A.map σ).mulVec v = σ ∘ A.mulVec (σ.symm ∘ v) := by
    have hh := map_apply_vec σ A (σ.symm ∘ v)
    rwa [show σ ∘ (σ.symm ∘ v) = v from funext fun k => σ.apply_symm_apply _] at hh
  apply ext_ideal D J
  · intro v hv
    rw [he,h.1 _ (hr σ.symm _ hv),h.1 _ hv]
    ext; simp
  intro v hv
  rw [he,h.2 _ (compl_defined D J hr σ.symm _ hv),h.2 _ hv]
  ext; simp

theorem Multiplier.separator (M : Multiplier D) (hs : 0 < D.s) : Separator D M.B := by
  refine ⟨M.rat,M.centroid,fun c he => ?_⟩
  let i : Fin D.s := ⟨0,hs⟩
  obtain ⟨q,hq⟩ := M.rational i i
  have hc : (q:ℂ) = c := by simpa [he] using hq
  obtain ⟨J,hJ⟩ := exists_atom D hs
  obtain ⟨v,_,hv⟩ := atom_nonzero hJ
  exact M.no_eigen hv q (by rw [he,smul_mulVec,one_mulVec,hc])

variable (D) in
theorem exists_separator (hs : D.s = 6) : ∃ A, Separator D A := by
  rcases split_or_multiplier D hs with ⟨J,hJ,hr⟩|hm
  · obtain ⟨A,ha⟩ := exists_signs D J
    exact ⟨A,ha.rat hr,ha.commute_bracket,ha.nonscalar hs hJ⟩
  obtain ⟨M⟩ := hm
  exact ⟨M.B,M.separator (by omega)⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## The linear system and determinant test -/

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
