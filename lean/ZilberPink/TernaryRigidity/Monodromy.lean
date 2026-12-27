import ZilberPink.ACNIndex
import ZilberPink.AdjointTraceTransport
import ZilberPink.FamilyComparison.Index
import ZilberPink.FrickeSpinMonodromy
import ZilberPink.LevelReturnMatrices
import ZilberPink.MultisectionKernel
import ZilberPink.PermutedBlocksIdentify
import ZilberPink.PermutedCentroid
import ZilberPink.PermutedDerivBlock
import ZilberPink.PermutedSpinRestriction
import ZilberPink.TernaryRigidity.Convergence
import ZilberPink.TernaryRigidity.HalfTurns
import ZilberPink.TernaryRigidity.Intertwining

/-!
# A ternary representation on the level-four kernel

The full group can permute the rational ideals. Level four preserves them.
The action of common powers on each ideal has trivial centralizer in the
special orthogonal group even after a finite-index restriction.
-/

namespace ZilberPink.HalfTurns
open Matrix Filter Coordinates AffineLine RiemannCover Trace
noncomputable section
theorem cube_conj {K : Type} [Field K] {Q : M3 K} {U W : SO Q} {A : M3 K} (ha : A.det ≠ 0)
    {t : K} (h : U.val.val * A = t • (A * W.val.val)) : U.val.val.trace^3 = W.val.val.trace^3 := by
  have ht := congrArg det h
  rw [det_mul, det_smul, Fintype.card_fin, det_mul, U.property.2, W.property.2, mul_one] at ht
  have hk : t^3 = 1 := mul_right_cancel₀ ha ht.symm
  have he := congrArg (fun B => (B * A⁻¹).trace) h
  dsimp only at he
  have hn := isUnit_iff_ne_zero.mpr ha
  rw [mul_assoc, mul_nonsing_inv A hn, mul_one, smul_mul_assoc, trace_smul, smul_eq_mul,
    Matrix.trace_mul_comm,←mul_assoc, nonsing_inv_mul A hn, one_mul] at he
  rw [he, mul_pow, hk, one_mul]

open scoped Topology

private theorem equal_of_cube {I : Type} {l : Filter I} {a : ℚ_[2]} {f : I → ℚ_[2]}
    (hf : Tendsto f l (𝓝 a)) (he : ∀ᶠ t in l, (f t)^3 = a^3) : ∀ᶠ t in l, f t = a := by
  by_cases ha : a = 0
  · subst a
    simpa using he
  have hn : a^2 + a*a + a^2 ≠ 0 := by
    rw [show a^2+a*a+a^2 = 3*a^2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ ha)
  have hp : Tendsto (fun t => (f t)^2 + a*f t + a^2) l (𝓝 (a^2+a*a+a^2)) :=
    ((hf.pow 2).add (tendsto_const_nhds.mul hf)).add tendsto_const_nhds
  filter_upwards [he, hp.eventually (eventually_ne_nhds hn)] with t ht hn'
  have hm : (f t - a)*((f t)^2+a*f t+a^2)=0 := by linear_combination ht
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hn')

end
end ZilberPink.HalfTurns

/-!
## Fixing the ideal projections at one finite level

Principal level four lies in the connected generic group. For the moving
variation the generic Lie algebra acts by inner derivations, so all ideal
projections commute with that group's action
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine Trace
noncomputable section

variable {P : Finset ℂ} {r : ℕ} (W : Variation (model P) r) (b : punctured P)

def levelFour : Completed b →* (Matrix (Fin r) (Fin r) (ZMod (2^2)))ˣ :=
  (LevelReturn.matrices (W.integerPiMatrices (mark b)) 2).comp (planeEquiv (mark b)).symm.toMonoidHom

theorem continuous_levelFour : Continuous (levelFour W b) :=
  (LevelReturn.matrices_continuous (W.integerPiMatrices (mark b)) 2).comp (planeEquiv_symm_continuous (mark b))

theorem principal_levelFour (g : (model P).Loops (mark b))
    (h : levelFour W b (eta _ (planeLoops (mark b) g)) = 1) :
    (W.loopChange (mark b) g).Principal 4 := by
  have he : eta (Loops b) (planeLoops (mark b) g) = planeEquiv (mark b) (eta _ g) :=
    (completedMap_eta _ _).symm
  change LevelReturn.matrices _ _ ((planeEquiv (mark b)).symm _) = 1 at h
  rw [he, MulEquiv.symm_apply_apply] at h
  refine ⟨W.integerPiMatrices (mark b) g, ?_, ?_⟩
  · exact (W.integerPiMatrices_cast _ g).trans (Variation.loopChange_left (A := ThreePointOptima.base P) W _ g).symm
  exact (LevelReturn.matrices_eta _ _ _).symm.trans (congrArg Units.val h)

theorem generic_levelFour (g : Loops b) (h : levelFour W b (eta _ g) = 1) :
    W.loopMatrices (classicalLine P) b g ∈ W.genericGroup (mark b) := by
  obtain ⟨u, rfl⟩ := (planeLoops_bijective (mark b)).2 g
  have he : W.loopMatrices (classicalLine P) b (planeLoops (mark b) u) = (W.loopChange (mark b) u).l :=
    (planeLoops_matrix (mark b) W u).trans (Variation.loopChange_left (A := ThreePointOptima.base P) W _ u).symm
  rw [he]
  apply W.principal_monodromy (smooth P) _ (Or.inr rfl) (principal_levelFour W b u h)
  rw [←W.loopChange_top]
  exact ⟨u, by trivial, rfl⟩

private theorem connected_generic (z : Space P) : IsPreconnected (W.genericGroup z) := by
  letI := (model P).pathConnected_points
  obtain ⟨x, _, hm⟩ := (W.group_isGreatest (whole (Space P))).1
  let γ := PathConnectedSpace.somePath ((model P).point x) ((model P).point z)
  let C := W.transportedFrame γ
  have he : W.genericGroup z = pointGroup W.weight W.label C.val :=
    (W.genericGroup_eq_transport (smooth P) hm γ).trans
      ((W.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  rw [he]
  exact (isConnected_pointGroup _ _ C.property).isPreconnected

namespace Supported
variable {b} {V : Variation (model P) r} {D : V.MonodromySplit (smooth P) (mark b)}
    {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s} (hB : Supported D J B)
include hB

theorem nondegenerate (hJ : IsAtom J) : B.Q.det ≠ 0 := by
  obtain ⟨a, H, h⟩ := exists_local_frame D J B hJ hB.image hB.kills (mark b) (hB.form _)
  exact h.self_of_nhds.2.1.nondegenerate

theorem commute_projection {U : Mat D.s} (hu : U ∈ D.moving.variation.genericGroup (mark b)) :
    Commute U (B.proj.sectionMap * B.proj.q) := by
  let W := D.moving.variation
  apply (W.rational_genericGroup (smooth P) (mark b)).commute_of_lie (connected_generic W _) _ hu
  intro T ht
  change T ∈ lieSpace (D.moving.variation.rational_genericGroup (smooth P) (mark b)) at ht
  rw [← D.fullLie,←D.adjointMap_range] at ht
  obtain ⟨u, rfl⟩ := ht
  have hm (K : LieIdeal ℂ (D.movingLie ℂ)) {v : Vec D.s} (hv : v ∈ D.idealCoordinates K) :
      (D.E.adjointMap ℂ u).mulVec v ∈ D.idealCoordinates K := by
    change D.movingLieEquiv ℂ ((D.E.adjointMap ℂ u).mulVec v) ∈ K
    rw [D.E.adjoint_mulVec, D.movingLieEquiv_br]
    exact K.lie_mem hv
  apply ext_ideal D J
  · intro v hv
    simp only [←mulVec_mulVec, hB.fixes hv, hB.fixes (hm J hv)]
  intro v hv
  simp only [←mulVec_mulVec, hB.kills _ hv, hB.kills _ (hm _ hv), mulVec_zero]

theorem generic_equations {U : Mat D.s} (hu : U ∈ D.moving.variation.genericGroup (mark b)) :
    B.proj.Respects U ∧ U * B.proj.sectionMap = B.proj.sectionMap * B.proj.l U ∧
      (B.proj.l U).transpose * B.Q.map (algebraMap ℚ ℂ) * B.proj.l U = B.Q.map (algebraMap ℚ ℂ) := by
  have hc : U * (B.proj.sectionMap * B.proj.q) = (B.proj.sectionMap * B.proj.q) * U :=
    (hB.commute_projection hu).eq
  have he : U * B.proj.sectionMap = B.proj.sectionMap * B.proj.l U := by
    simpa only [MTQuotient.l_apply, Matrix.mul_assoc, B.proj.right_inv, mul_one, Matrix.mul_one] using
      congrArg (· * B.proj.sectionMap) hc
  refine ⟨?_, he,(pairing_isometry_iff _ _ _).mp ?_⟩
  · change B.proj.q * U = B.proj.l U * B.proj.q
    simpa only [MTQuotient.l_apply,←Matrix.mul_assoc, B.proj.right_inv, Matrix.one_mul] using
      congrArg (B.proj.q * ·) hc.symm
  have ha := Variation.FullMonodromyLie.generic_le D.fullLie hu
  have ho := (pairing_isometry_iff _ _ _).mpr (FrickeSpin.monodromy_isometries _ ha).2
  intro v w
  rw [hB.form (mark b), hB.form (mark b), mulVec_mulVec, mulVec_mulVec,←he,←mulVec_mulVec,←mulVec_mulVec]
  exact ho _ _

theorem preserves_levelFour (g : Loops b) (hg : levelFour D.moving.variation b (eta _ g) = 1) :
    let U := D.moving.variation.loopMatrices (classicalLine P) b g
    B.proj.Respects U ∧ U * B.proj.sectionMap = B.proj.sectionMap * B.proj.l U ∧
      (B.proj.l U).transpose * B.Q.map (algebraMap ℚ ℂ) * B.proj.l U = B.Q.map (algebraMap ℚ ℂ) :=
  hB.generic_equations (generic_levelFour D.moving.variation b g hg)

end Supported
end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Dyadic action on a ternary summand

Density transfers the projection and isometry equations to the
completed level-four kernel. Only the restricted action is a
representation of this block
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine Trace HalfTurns
noncomputable section

variable {P : Finset ℂ} {r : ℕ} (W : Variation (model P) r) (b : punctured P)

def onLine : Completed b →* Matrix (Fin r) (Fin r) ℚ_[2] :=
  (W.dyadicPi (mark b)).comp (planeEquiv (mark b)).symm.toMonoidHom

theorem continuous_onLine : Continuous (onLine W b) :=
  (dyadic_continuous (W.integerPiMatrices (mark b))).comp (planeEquiv_symm_continuous (mark b))

theorem onLine_eta (ι : ℚ_[2] →+* ℂ) (g : Loops b) :
    (onLine W b (eta _ g)).map ι = W.loopMatrices (classicalLine P) b g := by
  obtain ⟨h, rfl⟩ := (planeLoops_bijective (mark b)).2 g
  have he : eta (Loops b) (planeLoops (mark b) h) = planeEquiv (mark b) (eta _ h) :=
    (completedMap_eta _ _).symm
  change (W.dyadicPi (mark b) ((planeEquiv (mark b)).symm _)).map ι = _
  rw [he, MulEquiv.symm_apply_apply]
  exact (W.map_dyadicPi_eta (mark b) ι h).trans (planeLoops_matrix (mark b) W h).symm

namespace Block
variable (B : Block r)

private def liftRat {i j : ℕ} (T : Matrix (Fin i) (Fin j) ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, T.map σ = T) : Matrix (Fin i) (Fin j) ℚ_[2] :=
  fun u v => ↑(rational_of_fixed (fun σ => congrFun (congrFun (h σ) u) v)).choose

private theorem map_liftRat {i j : ℕ} (T : Matrix (Fin i) (Fin j) ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, T.map σ = T) (ι : ℚ_[2] →+* ℂ) : (liftRat T h).map ι = T := by
  ext u v
  exact (map_ratCast ι _).trans (rational_of_fixed (fun σ => congrFun (congrFun (h σ) u) v)).choose_spec

def qTwo := liftRat B.proj.q B.proj.rational_q
def sTwo := liftRat B.proj.sectionMap B.proj.rational_section
def form := B.Q.map (algebraMap ℚ ℚ_[2])

theorem map_form (ι : ℚ_[2] →+* ℂ) : B.form.map ι = B.Q.map (algebraMap ℚ ℂ) :=
  Matrix.ext fun _ _ => map_ratCast ι _

def read (U : Matrix (Fin r) (Fin r) ℚ_[2]) := B.qTwo * U * B.sTwo

theorem map_read (ι : ℚ_[2] →+* ℂ) (U : Matrix (Fin r) (Fin r) ℚ_[2]) :
    (B.read U).map ι = B.proj.l (U.map ι) := by
  simp only [read, qTwo, sTwo, Matrix.map_mul, map_liftRat, MTQuotient.l_apply]

theorem read_one : B.read 1 = 1 := by
  obtain ⟨ι⟩ := padic_complex_embedding 2
  apply Matrix.map_injective ι.injective
  simp [B.map_read]

theorem continuous_read : Continuous B.read :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

end Block

variable {b} {V : Variation (model P) r} {D : V.MonodromySplit (smooth P) (mark b)}
    {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s}
namespace Supported
variable (hB : Supported D J B)
include hB
local notation "W" => D.moving.variation
local notation "π" => levelFour W b

theorem form_det (hJ : IsAtom J) : B.form.det ≠ 0 := by
  rw [show B.form.det = _ from ((algebraMap ℚ ℚ_[2]).map_det B.Q).symm]
  exact (map_ne_zero _).mpr (hB.nondegenerate hJ)

theorem completed_equations (g : (π).ker) :
    let A := onLine W b g.val
    B.qTwo * A = B.read A * B.qTwo ∧ (B.read A).transpose * B.form * B.read A = B.form := by
  let A := onLine W b
  let E := {x : Completed b | B.qTwo * A x = B.read (A x) * B.qTwo ∧
    (B.read (A x)).transpose * B.form * B.read (A x) = B.form}
  have ha := continuous_onLine W b
  have hc := B.continuous_read.comp ha
  have he : IsClosed E :=
    (isClosed_eq (continuous_const.matrix_mul ha) (hc.matrix_mul continuous_const)).inter
      (isClosed_eq ((hc.matrix_transpose.matrix_mul continuous_const).matrix_mul hc) continuous_const)
  have hk : IsOpen {x : Completed b | π x = 1} :=
    (isOpen_discrete {1}).preimage (continuous_levelFour W b)
  have hs : Set.range (eta (Loops b)) ⊆ {x : Completed b | π x = 1}ᶜ ∪ E := by
    rintro _ ⟨u, rfl⟩
    by_cases h : π (eta _ u) = 1
    swap
    · exact Or.inl h
    obtain ⟨hr, _, ho⟩ := hB.preserves_levelFour u h
    obtain ⟨ι⟩ := padic_complex_embedding 2
    right
    constructor
    · apply Matrix.map_injective ι.injective
      simp only [Matrix.map_mul, B.map_read, A, onLine_eta, Block.qTwo, Block.map_liftRat]
      exact hr
    apply Matrix.map_injective ι.injective
    simp only [Matrix.map_mul, Matrix.transpose_map, B.map_read, A, onLine_eta, B.map_form]
    exact ho
  exact (closure_minimal hs (hk.isClosed_compl.union he) (dense_eta (Loops b) g.val)).resolve_left
    (not_not.mpr g.property)

end Supported
end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## The determinant-normalized representation and its values on ordinary loops
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.Supported
open Matrix Coordinates PathCover RiemannCover AffineLine Trace HalfTurns
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {b : punctured P} {V : Variation (model P) r}
    {D : V.MonodromySplit (smooth P) (mark b)}
    {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s} (hB : Supported D J B) (hJ : IsAtom J)
local notation "W" => D.moving.variation
local notation "π" => levelFour W b

def projection : (π).ker →* M3 ℚ_[2] where
  toFun g := B.read (onLine W b g.val)
  map_one' := by rw [Subgroup.coe_one, map_one, B.read_one]
  map_mul' x y := by
    rw [Subgroup.coe_mul, map_mul]
    change B.qTwo * (_ * _) * B.sTwo = _
    rw [←Matrix.mul_assoc B.qTwo,(hB.completed_equations x).1]
    simp only [Block.read, Matrix.mul_assoc]

def representation : (π).ker →* SO B.form :=
  (normalize.comp hB.projection).toHomUnits.codRestrict (SO B.form) fun g =>
    normalize_mem (hB.form_det hJ) (hB.completed_equations g).2

theorem continuous_representation : Continuous (hB.representation hJ) := by
  have hd : Continuous hB.projection :=
    B.continuous_read.comp ((continuous_onLine W b).comp continuous_subtype_val)
  have hc : Continuous (normalize.comp hB.projection) := hd.matrix_det.smul hd
  have hu : Continuous (normalize.comp hB.projection).toHomUnits :=
    Units.continuous_iff.mpr ⟨hc, hc.comp continuous_inv⟩
  exact hu.subtype_mk _

theorem representation_eta (ι : ℚ_[2] →+* ℂ) (g : Loops b) (hg : π (eta _ g) = 1) :
    (hB.representation hJ ⟨eta _ g, hg⟩).val.val.map ι =
      normalize (B.proj.l ((W).loopMatrices (classicalLine P) b g)) := by
  let U := B.read (onLine W b (eta _ g))
  have hh : U.map ι = B.proj.l ((W).loopMatrices (classicalLine P) b g) := by
    rw [show U = _ from rfl, B.map_read, onLine_eta]
  rw [←hh]
  change (U.det • U).map ι = (U.map ι).det • U.map ι
  rw [show (U.map ι).det = ι U.det from (ι.map_det U).symm]
  ext i j
  exact map_mul ι _ _

theorem powered_eta (ι : ℚ_[2] →+* ℂ) (M : ℕ) (hM : ∀ g, π (g^M) = 1) (g : Loops b) :
    (LocalAction.powered π (hB.representation hJ) M hM (eta _ g)).val.val.map ι =
      normalize (B.proj.l ((W).loopMatrices (classicalLine P) b (g^M))) := by
  have hg : π (eta _ (g^M)) = 1 := by rw [map_pow]; exact hM _
  rw [←hB.representation_eta hJ ι _ hg]
  simp only [LocalAction.powered, map_pow]

end
end ZilberPink.Fuchsian.SpinSquare.Permuted.Supported

/-!
## From powers to the moving adjoint action

For a principal-level-three element, the Zariski closure of the
cyclic subgroup generated by a positive power contains that element
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Set PrincipalLevel AffineLine
open private principal_of_power from ZilberPink.FamilyComparison.Index
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {z : Space P} {V : Variation (model P) r}
    (D : V.MonodromySplit (smooth P) z)
local notation "W" => D.moving.variation
local notation "ρ" => D.moving.variation.loopChange z

theorem centroid_of_powers {H : Subgroup ((model P).Loops z)} (hi : H.FiniteIndex)
    {M : ℕ} (hM : 0 < M) {T : Mat D.s}
    (h : ∀ g ∈ H, Commute (ρ (g^M)).l T) : Centroid D T := by
  let K := integralKernel ((W).integerPiMatrices z) 3
  letI : K.FiniteIndex := ⟨(index_integralKernel _ _).1.ne'⟩
  letI := hi
  let U := H ⊓ K
  let Δ := U.map ρ
  have hm (g : (model P).Loops z) : ρ g ∈ (W).monodromyGroup z := by
    rw [←(W).loopChange_top]
    exact ⟨g, by trivial, rfl⟩
  have hc (g : (model P).Loops z) (hg : g ∈ U) : Commute (ρ g).l T := by
    have hp : (ρ g).Principal 3 :=
      ⟨_,((W).integerPiMatrices_cast z g).trans
        (Variation.loopChange_left (A := ThreePointOptima.base P) W z g).symm,
        (mem_integralKernel _ _ _).mp hg.2⟩
    let E := Subgroup.zpowers (ρ g ^ M)
    have hI : (ρ g ^ M).integral := by
      rw [←map_pow]
      obtain ⟨γ, hγ⟩ := hm (g^M)
      exact hγ ▸ (W).transportChange_integral γ
    have ht := principal_of_power (rational_matrixClosure E) hp hM hI
      (mem_matrixClosure E (Subgroup.mem_zpowers _))
    refine Arithmetic.commutes_on_span T ?_ (MatrixWords.affine_mem_span ht.2)
    rintro _ ⟨x,⟨k, rfl⟩, rfl⟩
    have he : (ρ g ^ M)^k = ρ ((g^k)^M) := by
      rw [map_pow, map_zpow,←zpow_natCast,←_root_.zpow_mul, Int.mul_comm, _root_.zpow_mul, zpow_natCast]
    change ((ρ g ^ M)^k).l * T = T * ((ρ g ^ M)^k).l
    rw [he]
    exact (h _ (H.zpow_mem hg.1 k)).eq
  have hd : Δ ≤ (W).monodromyGroup z := by rw [←(W).loopChange_top]; exact Subgroup.map_mono le_top
  have hn : Δ.relIndex ((W).monodromyGroup z) ≠ 0 := by
    rw [←(W).loopChange_top, show Δ = U.map ρ from rfl, Subgroup.relIndex_map_map, top_sup_eq,
      Subgroup.relIndex_top_right]
    exact (Subgroup.finiteIndex_of_le (H := U) le_sup_left).index_ne_zero
  intro u
  have ht : D.E.adjointMap ℂ u ∈ lie (matrixClosure ((W).monodromyGroup z)) :=
    D.adjointMap_mem_monodromyLie u
  rw [←lie_matrixClosure_eq hd hn] at ht
  let L := Submodule.span ℂ (RationalChange.l '' (Δ : Set (RationalChange D.s)))
  have hs : matrixClosure Δ ⊆ (L : Set (Mat D.s)) := fun _ h => MatrixWords.affine_mem_span h.2
  apply Commute.symm
  refine Arithmetic.commutes_on_span T ?_ (lie_subset_submodule hs ht)
  rintro _ ⟨_,⟨g, hg, rfl⟩, rfl⟩
  exact (hc g hg).eq

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Rigidity of powered block returns

The power need only take every loop into the common level-four kernel.
Consequently each powered block function has trivial special-orthogonal
centralizer even on arbitrary finite-index subgroups
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.Supported
open Matrix Coordinates PathCover RiemannCover AffineLine Trace HalfTurns
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {b : punctured P} {V : Variation (model P) r}
    {D : V.MonodromySplit (smooth P) (mark b)}
    {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s} (hB : Supported D J B) (hJ : IsAtom J)
local notation "W" => D.moving.variation
local notation "π" => levelFour W b
include hB hJ

private theorem commute_extended (g : Loops b) (hg : π (eta _ g) = 1) (T : Mat 3)
    (h : Commute (normalize (B.proj.l ((W).loopMatrices (classicalLine P) b g))) T) :
    Commute ((W).loopMatrices (classicalLine P) b g) (B.extend T) := by
  let U := (W).loopMatrices (classicalLine P) b g
  let A := B.proj.l U
  obtain ⟨hq, hs, ho⟩ := hB.preserves_levelFour g hg
  have hdet : (B.Q.map (algebraMap ℚ ℂ)).det ≠ 0 := by
    rw [show (B.Q.map (algebraMap ℚ ℂ)).det = _ from ((algebraMap ℚ ℂ).map_det B.Q).symm]
    exact (map_ne_zero _).mpr (hB.nondegenerate hJ)
  have ha : A.det^2 = 1 := det_sq hdet ho
  change (A.det • A)*T = T*(A.det • A) at h
  have hc : A*T=T*A := by
    simpa only [smul_mul_assoc, mul_smul_comm, smul_smul,←pow_two, ha, one_smul] using
      congrArg (fun X => A.det • X) h
  change B.proj.q * U = A * B.proj.q at hq
  change U * B.proj.sectionMap = B.proj.sectionMap * A at hs
  change U * (B.proj.sectionMap*T*B.proj.q) = (B.proj.sectionMap*T*B.proj.q)*U
  rw [←Matrix.mul_assoc U,←Matrix.mul_assoc U, hs, Matrix.mul_assoc B.proj.sectionMap A, hc,
    Matrix.mul_assoc (B.proj.sectionMap*T), hq]
  simp only [Matrix.mul_assoc]

private theorem scalar_projection (T : Mat 3) (h : Centroid D (B.extend T)) :
    T = T 0 0 • (1 : Mat 3) := by
  obtain ⟨c, hc⟩ := h.scalar_on_atom hJ
  have he : T = c • (1 : Mat 3) := by
    rw [←B.l_extend T, MTQuotient.l_apply]
    refine Matrix.ext_iff_mulVec.mpr fun u => ?_
    rw [←mulVec_mulVec,←mulVec_mulVec, hc _ (hB.lands u), mulVec_smul, mulVec_mulVec,
      B.proj.right_inv, smul_mulVec]
  have hk : T 0 0 = c := by rw [he]; simp
  rw [hk, he]

/-- The centralizer of the powered geometric returns consists of scalars
even on a finite-index test group and after extension of scalars. -/
theorem scalar_powered {M : ℕ} (hm : 0 < M) (hM : ∀ a, π (a^M) = 1)
    {H : Subgroup ((model P).Loops (mark b))} (hi : H.FiniteIndex)
    (ι : ℚ_[2] →+* ℂ) (T : Mat 3)
    (h : ∀ g ∈ H, Commute
      ((LocalAction.powered π (hB.representation hJ) M hM (eta _ (planeLoops (mark b) g))).val.val.map ι) T) :
    T = T 0 0 • (1 : Mat 3) := by
  apply scalar_projection hB hJ
  refine centroid_of_powers D hi hm fun g hg => ?_
  let u : Loops b := planeLoops (mark b) g
  have hh := h g hg
  rw [hB.powered_eta hJ ι M hM] at hh
  have hk : π (eta _ (u^M)) = 1 := by rw [map_pow]; exact hM _
  have he : (W).loopMatrices (classicalLine P) b (u^M) = ((W).loopChange (mark b) (g^M)).l := by
    rw [show u^M = planeLoops (mark b) (g^M) from (map_pow _ _ _).symm]
    exact (planeLoops_matrix (mark b) W _).trans (Variation.loopChange_left (A := ThreePointOptima.base P) W _ _).symm
  rw [←he]
  exact commute_extended hB hJ _ hk T hh

theorem rigid_powered {M : ℕ} (hm : 0 < M) (hM : ∀ a, π (a^M) = 1) :
    LocalAction.RigidCentralizer (LocalAction.powered π (hB.representation hJ) M hM) := by
  apply LocalAction.RigidCentralizer.of_comp (p := (eta (Loops b)).comp (planeLoops (mark b)))
  intro H hi v hv
  obtain ⟨ι⟩ := padic_complex_embedding 2
  let T := v.val.val.map ι
  have h : T = T 0 0 • (1 : Mat 3) := by
    refine hB.scalar_powered hJ hm hM hi ι T fun g hg => ?_
    let u : Loops b := planeLoops (mark b) g
    let A := LocalAction.powered π (hB.representation hJ) M hM (eta _ u)
    have hh := congrArg (fun x : SO B.form => x.val.val.map ι) (hv g hg).symm
    change (A.val.val * v.val.val).map ι = (v.val.val * A.val.val).map ι at hh
    rw [Matrix.map_mul, Matrix.map_mul] at hh
    exact hh
  apply SO.scalar (hB.form_det hJ) v (c := v.val.val 0 0)
  ext i j
  apply ι.injective
  have ht := congrArg (fun A : Mat 3 => A i j) h
  by_cases e : i = j <;> simpa [e, T] using ht

end
end ZilberPink.Fuchsian.SpinSquare.Permuted.Supported
