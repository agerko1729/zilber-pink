import Mathlib.LinearAlgebra.Matrix.Vec
import ZilberPink.ArithmeticTransport.LineSections
import ZilberPink.TernaryComparison.Germs

/-!
# Recovering an exact intertwiner for marked sections

`localAction_pair` uses paired equations on a finite-index group of
geometric loops. A scalar ambiguity disappears after taking sixth
powers. On the level-four lattice, intertwining a positive power
suffices to intertwine the two original matrices.
-/

/-!
## Intertwiners at dyadic level four

A virtual intertwiner for principal-level actions is an actual
intertwiner. Its coefficients need not preserve either lattice.
-/

namespace ZilberPink.PrincipalLevel
open Matrix
open scoped Kronecker
noncomputable section
local notation "R" => ℤ_[2]
variable {i j K : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

private theorem map_sandwich [CommRing K] (f : R →+* K) (A : Matrix i i R) (B : Matrix j j R) :
    f.mapMatrix (B.transpose ⊗ₖ A) = (f.mapMatrix B).transpose ⊗ₖ f.mapMatrix A :=
  Matrix.ext fun _ _ => map_mul f _ _

variable [Field K] (f : R →+* K)

private theorem sandwich_pow (A : Matrix i i R) (B : Matrix j j R) (T : Matrix i j K) (n : ℕ) :
    (f.mapMatrix ((B.transpose ⊗ₖ A)^n)).mulVec T.vec =
      ((f.mapMatrix A)^n * T * (f.mapMatrix B)^n).vec := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, ←mulVec_mulVec, ih, map_sandwich, kronecker_mulVec_vec, transpose_transpose,
      pow_succ' (f.mapMatrix A), pow_succ (f.mapMatrix B)]
    simp only [Matrix.mul_assoc]

theorem intertwines_of_power (hf : Function.Injective f) {A : Matrix i i R} {B C : Matrix j j R}
    (hA : A.map (PadicInt.toZModPow 2) = 1) (hB : B.map (PadicInt.toZModPow 2) = 1)
    (hBC : B*C=1) (hCB : C*B=1) {n : ℕ} (hn : 0 < n) {T : Matrix i j K}
    (h : (f.mapMatrix A)^n * T = T * (f.mapMatrix B)^n) :
    f.mapMatrix A * T = T * f.mapMatrix B := by
  let g : R →+* ZMod (2^2) := PadicInt.toZModPow 2
  have hc : g.mapMatrix C = 1 := by
    have he := congrArg (g.mapMatrix (m:=j)) hBC
    rwa [map_mul, show g.mapMatrix B = 1 from hB, one_mul, map_one] at he
  have hl : g.mapMatrix (C.transpose ⊗ₖ A) = 1 := by
    rw [map_sandwich, hc, show g.mapMatrix A = 1 from hA, transpose_one, one_kronecker_one]
  have hh : (f.mapMatrix B)^n * (f.mapMatrix C)^n = 1 := by
    have ht : Commute B C := hBC.trans hCB.symm
    rw [←map_pow, ←map_pow, ←map_mul, ←ht.mul_pow, hBC, one_pow, map_one]
  have hp : (f.mapMatrix ((C.transpose ⊗ₖ A)^n)).mulVec T.vec = T.vec := by
    rw [sandwich_pow, h, Matrix.mul_assoc, hh, Matrix.mul_one]
  have hv := fixed_dyadic f hf hl hn hp
  rw [map_sandwich, kronecker_mulVec_vec, transpose_transpose, vec_inj] at hv
  nth_rewrite 2 [←hv]
  rw [Matrix.mul_assoc, ←map_mul, hCB, map_one, Matrix.mul_one]

end
end ZilberPink.PrincipalLevel

/-! ## Powers of a pair of projected monodromy characters -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine Trace HalfTurns Filter Set
noncomputable section

variable {P P' : Finset ℂ} {b : punctured P} {c : punctured P'} {r : ℕ} {V : Variation (model P) r}
  {D : V.MonodromySplit (smooth P) (mark b)}
  {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s}

/-- Ordinary and twisted comparisons use the same partner. -/
def MatchedPowers {Q Q' : M3 ℚ_[2]} (u : Completed b → SO Q) (v : Completed c → SO Q')
    (T : M3 ℚ_[2]) (σ : baseAut b) (τ : baseAut c) : Prop :=
  ∃ H : Subgroup (Loops b), H.FiniteIndex ∧ ∀ g ∈ H, ∃ w : Loops c,
    T * (u (eta _ g)).val.val = (v (eta _ w)).val.val * T ∧
    T * (u (profiniteAction b σ (eta _ g))).val.val = (v (profiniteAction c τ (eta _ w))).val.val * T

namespace Supported
variable (hB : Supported D J B) (hJ : IsAtom J)
local notation "W" => D.moving.variation

include hB hJ in
theorem generic_det_sq {U : Mat D.s} (hu : U ∈ (W).genericGroup (mark b)) :
    (B.proj.l U).det^2 = 1 := by
  have hn : (B.Q.map (algebraMap ℚ ℂ)).det ≠ 0 := by
    rw [show (B.Q.map (algebraMap ℚ ℂ)).det = _ from ((algebraMap ℚ ℂ).map_det B.Q).symm]
    exact (map_ne_zero _).mpr (hB.nondegenerate hJ)
  exact det_sq hn (hB.generic_equations hu).2.2

variable (M : ℕ) (hM : ∀ g, levelFour D.moving.variation b (g^M) = 1)
  (ι : ℚ_[2] →+* ℂ)

abbrev powerMap (a : Completed b) := (hB.powerSystem hJ M hM a).val.val.map ι

theorem powerMap_eq (a : Completed b) :
    hB.powerMap hJ M hM ι a = normalize (B.proj.l ((onLine W b (a^M)).map ι)) := by
  let Y := B.read (onLine W b (a^M))
  rw [←B.map_read]
  change (Y.det • Y).map ι = (Y.map ι).det • Y.map ι
  rw [show (Y.map ι).det = ι Y.det from (ι.map_det Y).symm]
  ext i j
  exact map_mul ι _ _

theorem scalar_powerMap {H : Subgroup (Loops b)} (hi : H.FiniteIndex) (hm : 0 < M) (A : Mat 3)
    (h : ∀ g ∈ H, Commute (hB.powerMap hJ M hM ι (eta _ g)) A) :
    A = A 0 0 • (1 : Mat 3) := by
  let p := planeLoops (mark b)
  have ht : (H.comap p).FiniteIndex := by
    letI := hi
    rw [Subgroup.finiteIndex_iff, Subgroup.index_comap]
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (H := H) (K := p.range)).relIndex_ne_zero
  exact hB.scalar_powered hJ hm hM ht ι A fun g hg => h (p g) hg

theorem powerMap_intertwines {U : Mat D.s} (hu : U ∈ (W).genericGroup (mark b))
    {σ : baseAut b} (he : ∀ a, (onLine W b (profiniteAction b σ a)).map ι * U = U * (onLine W b a).map ι)
    (a : Completed b) :
    hB.powerMap hJ M hM ι (profiniteAction b σ a) * B.proj.l U =
      B.proj.l U * hB.powerMap hJ M hM ι a := by
  let X := B.proj.l U
  let Z := (onLine W b (a^M)).map ι
  let Z' := (onLine W b (profiniteAction b σ (a^M))).map ι
  have hX : X.det ≠ 0 := by
    have hh := hB.generic_det_sq hJ hu
    change X.det^2 = 1 at hh
    intro hz
    simp [hz] at hh
  obtain ⟨hq, hs, _⟩ := hB.generic_equations hu
  have h : B.proj.l Z' * X = X * B.proj.l Z := by
    change (B.proj.q * Z' * B.proj.sectionMap) * X = X * (B.proj.q * Z * B.proj.sectionMap)
    rw [Matrix.mul_assoc, ←hs, ←Matrix.mul_assoc, Matrix.mul_assoc B.proj.q, he,
      ←Matrix.mul_assoc B.proj.q, show B.proj.q * U = X * B.proj.q from hq]
    simp only [Matrix.mul_assoc, Z]
  have hd : (B.proj.l Z').det = (B.proj.l Z).det := by
    have hh := congrArg Matrix.det h
    rw [det_mul, det_mul, mul_comm X.det] at hh
    exact mul_right_cancel₀ hX hh
  rw [powerMap_eq, powerMap_eq, ←map_pow]
  change ((B.proj.l Z').det • B.proj.l Z') * X = X * ((B.proj.l Z).det • B.proj.l Z)
  rw [hd, smul_mul_assoc, mul_smul_comm, h]

end Supported
end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Comparison of two section matrices along a common branch -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine Trace HalfTurns Filter Set
noncomputable section

variable {P P' : Finset ℂ} {b : punctured P} {c : punctured P'} {r : ℕ} {V : Variation (model P) r}
  {D : V.MonodromySplit (smooth P) (mark b)}
  {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s}

variable {r' : ℕ} {V' : Variation (model P') r'} {D' : V'.MonodromySplit (smooth P') (mark c)}
  {J' : LieIdeal ℂ (D'.movingLie ℂ)} {B' : Block D'.s}
  {hB : Supported D J B} {hJ : IsAtom J} {hC : Supported D' J' B'} {hL : IsAtom J'}
  {M : ℕ} {hM : ∀ g, levelFour D.moving.variation b (g^M) = 1}
  {hN : ∀ g, levelFour D'.moving.variation c (g^M) = 1}

private theorem relative_commutes {U V W Z X Y T : Mat 3}
    (hY : IsUnit (Y*T).det) (ha : T*U=V*T) (hb : T*W=Z*T) (hc : W*X=X*U) (hd : Z*Y=Y*V) :
    Commute U ((Y*T)⁻¹ * (T*X)) := by
  have hs : (Y*T)*U = Z*(Y*T) := by rw [mul_assoc, ha, ←mul_assoc, ←hd, mul_assoc]
  have ht : (T*X)*U = Z*(T*X) := by rw [mul_assoc, ←hc, ←mul_assoc, hb, mul_assoc]
  have hr : U*(Y*T)⁻¹ = (Y*T)⁻¹ * Z := by
    let A := Y*T
    change U*A⁻¹ = A⁻¹*Z
    calc
      U*A⁻¹ = A⁻¹*(A*U)*A⁻¹ := by rw [←mul_assoc A⁻¹, nonsing_inv_mul _ hY, one_mul]
      _ = A⁻¹*Z := by rw [hs, mul_assoc, mul_assoc Z, mul_nonsing_inv _ hY, mul_one]
  change U * _ = _ * U
  rw [←mul_assoc U, hr, mul_assoc, mul_assoc _ (T*X), ht]

private theorem sixth {T X Y : Mat 3} (ht : T.det ≠ 0)
    (hx : X.det^2 = 1) (hy : Y.det^2 = 1) {a : ℂ} (h : T*X = a • (Y*T)) :
    T*X^6 = Y^6*T := by
  have he := congrArg det h
  rw [det_mul, det_smul, Fintype.card_fin, det_mul, mul_comm T.det, ←mul_assoc] at he
  have hd := mul_right_cancel₀ ht he
  have hh := congrArg (fun t : ℂ => t^2) hd
  dsimp only at hh
  rw [hx, mul_pow, hy, mul_one, ←pow_mul] at hh
  have hm : SemiconjBy T X (a • Y) := by
    change T*X = (a • Y)*T
    rw [smul_mul_assoc, h]
  have hg := (hm.pow_right 6).eq
  rwa [smul_pow, show a^6=1 from hh.symm, one_smul] at hg

/-- Embed the matrix between the two supported summands, extended by
zero on the complement of the source. -/
def across (B : Block r) (F : Block r') (T : Mat 3) := F.proj.sectionMap * T * B.proj.q

theorem MatchedPowers.intertwines {T : M3 ℚ_[2]} {σ : baseAut b} {τ : baseAut c}
    (h : MatchedPowers (hB.powerSystem hJ M hM) (hC.powerSystem hL M hN) T σ τ)
    (hm : 0 < M) (ht : T.det ≠ 0) (ι : ℚ_[2] →+* ℂ)
    {X : Mat D.s} {Y : Mat D'.s}
    (hx : X ∈ D.moving.variation.genericGroup (mark b)) (hy : Y ∈ D'.moving.variation.genericGroup (mark c))
    (hs : ∀ a, (onLine D.moving.variation b (profiniteAction b σ a)).map ι * X =
      X * (onLine D.moving.variation b a).map ι)
    (ht' : ∀ a, (onLine D'.moving.variation c (profiniteAction c τ a)).map ι * Y =
      Y * (onLine D'.moving.variation c a).map ι) :
    Y^6 * across B B' (T.map ι) = across B B' (T.map ι) * X^6 := by
  let R := T.map ι
  let U := B.proj.l X
  let V₁ := B'.proj.l Y
  have hR : R.det ≠ 0 := by
    rw [show R.det = ι T.det from (ι.map_det T).symm]
    exact (map_ne_zero _).mpr ht
  have hv : V₁.det^2 = 1 := hC.generic_det_sq hL hy
  have hi : IsUnit (V₁*R).det := by
    rw [det_mul, isUnit_iff_ne_zero]
    exact mul_ne_zero (by intro hf; simp [hf] at hv) hR
  let L := (V₁*R)⁻¹ * (R*U)
  obtain ⟨H, hH, hl⟩ := h
  have he : L = L 0 0 • (1 : Mat 3) := by
    refine hB.scalar_powerMap hJ M hM ι hH hm L (fun g hg => ?_)
    obtain ⟨w, ha, hb⟩ := hl g hg
    have ha' := congrArg (fun Z : M3 ℚ_[2] => Z.map ι) ha
    have hb' := congrArg (fun Z : M3 ℚ_[2] => Z.map ι) hb
    simp only [Matrix.map_mul] at ha' hb'
    exact relative_commutes hi ha' hb' (hB.powerMap_intertwines hJ M hM ι hx hs _)
      (hC.powerMap_intertwines hL M hN ι hy ht' _)
  have hu : R*U = L 0 0 • (V₁*R) := by
    have hk := congrArg ((V₁*R) * ·) he
    change (V₁*R)*((V₁*R)⁻¹*(R*U)) = (V₁*R)*(L 0 0 • 1) at hk
    rwa [←mul_assoc, mul_nonsing_inv _ hi, one_mul, mul_smul_comm, mul_one] at hk
  have hh := sixth hR (hB.generic_det_sq hJ hx) hv hu
  have hq : ∀ n : ℕ, B.proj.q * X^n = U^n * B.proj.q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ←Matrix.mul_assoc, ih, Matrix.mul_assoc, show B.proj.q * X = U * B.proj.q from
        (hB.generic_equations hx).1, ←Matrix.mul_assoc, pow_succ]
  have hc : ∀ n : ℕ, Y^n * B'.proj.sectionMap = B'.proj.sectionMap * V₁^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, ←Matrix.mul_assoc, show Y * B'.proj.sectionMap =
        B'.proj.sectionMap * V₁ from (hC.generic_equations hy).2.1, Matrix.mul_assoc, pow_succ']
  change Y^6 * (B'.proj.sectionMap * R * B.proj.q) = (B'.proj.sectionMap * R * B.proj.q) * X^6
  rw [←Matrix.mul_assoc, ←Matrix.mul_assoc, hc, Matrix.mul_assoc B'.proj.sectionMap (V₁^6), ←hh]
  simp only [Matrix.mul_assoc, hq, U]

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Comparing principal matrices with geometric monodromy at a mark -/

namespace ZilberPink.Coordinates.Variation
open Matrix Set Tensor Arithmetic DyadicOrbit.MatrixRows PrincipalLevel
noncomputable section
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (x : X) {Γ : Type} [Group Γ]
    (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2])

include hs in
theorem level_mem_generic (hz : ∀ g, InClosure ℚ_[2] (range (V.dyadicPi x))
    ((τ g).map (algebraMap ℤ_[2] ℚ_[2]))) (ι : ℚ_[2] →+* ℂ)
    (g : Γ) (hg : g ∈ levelFour τ) : inComplex τ ι g ∈ V.genericGroup x := by
  obtain ⟨E⟩ := exists_lineDetector (V.rational_genericGroup hs x)
  have h := V.stable_at_level hs x E τ Subset.rfl hz
  exact (E.isStable_iff _ ι).mp h ⟨⟨g, hg⟩, rfl⟩

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine Trace HalfTurns Filter Set
noncomputable section
variable {P : Finset ℂ} {b : punctured P} {r : ℕ} {V : Variation (model P) r}

def Implements (V : Variation (model P) r) (ι : ℚ_[2] →+* ℂ) (σ : baseAut b) (X : Mat r) : Prop :=
  ∀ a, (onLine V b (profiniteAction b σ a)).map ι * X = X * (onLine V b a).map ι

variable {ι : ℚ_[2] →+* ℂ} {σ : baseAut b} {X : Mat r}

theorem Implements.pow (hx : Implements V ι σ X) (n : ℕ) : Implements V ι (σ^n) (X^n) := by
  induction n with
  | zero => simp [Implements]
  | succ n ih =>
    intro a
    rw [pow_succ' σ, map_mul, MulAut.mul_apply, pow_succ' X,
      ←mul_assoc, hx, mul_assoc, ih, ←mul_assoc]

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## The arithmetic section in the local marking -/

namespace ZilberPink.Coordinates.CurveAction.IntegralExtension
open RiemannCover PrincipalLevel
noncomputable section
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} {h : G.Arithmetic}
    {x y : X} {V : Variation M r} {hy : M.AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (V.dyadicPi y))
    (hx : M.AlgebraicPoint x) (A : G.MarkedPair x y (S.curveMark hx))
    (γ : Path (M.point x) (M.point y))

theorem markFour_local : S.markFour hx A γ ≤ levelFour (S.localAction hx A γ) := by
  intro g hg
  have e := (mem_levelFour S.τ (S.atCurve hx A γ g)).1 hg
  apply (mem_levelFour (S.localAction hx A γ) g).2
  change ((V.dyadicTransport γ).inv * S.τ (S.atCurve hx A γ g) * (V.dyadicTransport γ).val).map _ = 1
  rw [Matrix.map_mul, Matrix.map_mul, e, mul_one, ← Matrix.map_mul, Units.inv_val]
  exact Matrix.map_one _ (map_zero _) (map_one _)

end
end ZilberPink.Coordinates.CurveAction.IntegralExtension

namespace ZilberPink.Coordinates.AffineLine
open RiemannCover PathCover
noncomputable section
variable {P : Finset ℂ} {b : punctured P}

private theorem forget_id {f : Space P → Space P}
    (hf : (model P).RegularInCharts (model P) f) (hi : f = id)
    {x : Space P} (k : MulAut ((model P).LoopCompletion x)) (g : GalQ)
    (σ : baseAut (planePoint (f x))) (hσ : Extends σ.val g)
    (e : ∀ u, planeEquiv (f x) (hf.completed x (k u)) =
      profiniteAction (planePoint (f x)) σ (planeEquiv (f x) (hf.completed x u))) :
    ∃ s : baseAut (planePoint x), Extends s.val g ∧
      ∀ u, planeEquiv x (k u) = profiniteAction (planePoint x) s (planeEquiv x u) := by
  subst f
  have he (u) : hf.completed x u = u := by
    refine Trace.completed_ext (Trace.completedMap_continuous (hf.loops x)) continuous_id ?_ u
    intro a
    rw [Trace.completedMap_eta]
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (.mk γ) = a at hγ
    subst a
    rfl
  refine ⟨σ, hσ, fun u => ?_⟩
  exact (congrArg (planeEquiv x) (he (k u))).symm.trans
    ((e u).trans (congrArg (fun w => profiniteAction (planePoint x) σ (planeEquiv x w)) (he u)))

theorem identity_action (h : (identityCover P).projection.Arithmetic)
    (hx : (model P).AlgebraicPoint (mark b)) (g : h.galoisGroup hx) :
    ∃ s : baseAut b, Extends s.val g.val.val ∧
      ∀ u, planeEquiv (mark b) (h.galoisAction hx g u) = profiniteAction b s (planeEquiv (mark b) u) := by
  apply forget_id (identityCover P).projection.regular (funext identity_projection)
    (h.galoisAction hx g) g.val.val (extension g.val) (extends_extension g.val)
  intro u
  rw [h.completed_galoisAction, galoisAction_plane]
  rfl

end
end ZilberPink.Coordinates.AffineLine

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine CurveAction DyadicOrbit.MatrixRows
noncomputable section

variable {P : Finset ℂ} {b : punctured P} {y : Space P} {r : ℕ} {W : Variation (model P) r}
    {h : (identityCover P).projection.Arithmetic} {hy : (model P).AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (W.dyadicPi y))
    (hx : (model P).AlgebraicPoint (mark b))
    (A : (identityCover P).projection.MarkedPair (mark b) y (S.curveMark hx))
    (γ : Path ((model P).point (mark b)) ((model P).point y))

theorem localAction_implements (ι : ℚ_[2] →+* ℂ) (g : S.curveMark hx) :
    ∃ σ : baseAut b, Extends σ.val g.val ∧ Implements W ι σ (inComplex (S.localAction hx A γ) ι g) := by
  obtain ⟨σ, hσ, e⟩ := identity_action h hx (A.atSource h hx g)
  refine ⟨σ, hσ, ?_⟩
  intro a
  obtain ⟨u, rfl⟩ := (planeEquiv (mark b)).surjective a
  rw [← e]
  have ec (v) : onLine W b (planeEquiv (mark b) v) = W.dyadicPi (mark b) v :=
    congrArg (W.dyadicPi (mark b)) ((planeEquiv (mark b)).symm_apply_apply v)
  rw [ec, ec]
  have t := congrArg (fun U : Matrix (Fin r) (Fin r) ℚ_[2] => U.map ι)
    (S.localAction_intertwines hx A γ g u).symm
  simp only [Matrix.map_mul] at t
  exact t

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## A simultaneous lift of the arithmetic action at two marks -/

namespace ZilberPink.RiemannCover
open PathCover Coordinates Set ConjugateCount Arithmetic Filter
open private fixesNumbers fixesNumbers_index pointwise_field from ZilberPink.TraceCorrespondence.Uniform
noncomputable section
variable {P Q : Finset ℂ} {b : punctured P} {c : punctured Q}

theorem Extends.pow {σ : ℂ ≃+* ℂ} {g : GalQ} (h : Extends σ g) (n : ℕ) :
    Extends (σ^n) (g^n) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

/-- Replace the two lifts of one Galois element by a single complex automorphism
fixing the parameters. This requires a common positive power. -/
theorem paired_lift (hQ : ∀ a ∈ Q, IsAlgebraic ℚ a) (hc : IsAlgebraic ℚ c.val)
    {g : GalQ} {σ : baseAut b} {τ : baseAut c}
    (hσ : Extends σ.val g) (hτ : Extends τ.val g) (s : Finset ℂ) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : baseAut b, ∃ v : baseAut c,
      (∀ x ∈ s, u.val x = x) ∧ u.val = v.val ∧
      profiniteAction b u = profiniteAction b (σ^n) ∧ profiniteAction c v = profiniteAction c (τ^n) := by
  classical
  let K := markField b
  haveI : Countable K := countable_markField b
  obtain ⟨D, hD, hfix⟩ := relative_tuple K (insert b.val P ∪ insert c.val Q ∪ s)
  have hi := fixesNumbers_index b D hD
  obtain ⟨n, hn, _, hf⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hi.index_ne_zero σ
  have hp : ∀ t ∈ P, (σ^n).val t = t := fun t ht => hf t (Finset.mem_union_left _ ht)
  obtain ⟨w, hw, he⟩ := hfix (σ^n).val (fun t => pointwise_field b ⟨σ^n, hp⟩ t.val t.property)
    (fun t ht => hf t (Finset.mem_union_right _ ht))
  let u : baseAut b := ⟨w, baseAut_of_fixing fun _ h => hw _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))⟩
  let v : baseAut c := ⟨w, baseAut_of_fixing fun _ h => hw _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))⟩
  refine ⟨n, hn, u, v, fun _ h => hw _ (Finset.mem_union_right _ h), rfl, same_action_on_closure b _ _ he,
    profiniteAction_congr hQ hc fun t ht => ?_⟩
  let a : Kbar := ⟨t, mem_algebraicClosure_iff.mpr ht⟩
  let z : algebraicClosure K ℂ := ⟨t, mem_algebraicClosure_iff.mpr (ht.isIntegral.tower_top (A:=K)).isAlgebraic⟩
  exact (he z).trans ((hσ.pow n a).trans (hτ.pow n a).symm)

end
end ZilberPink.RiemannCover

/-! ## Exact arithmetic comparison of a rational correspondence at two marks -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates PathCover RiemannCover AffineLine Trace HalfTurns Filter Set
noncomputable section

variable {P P' : Finset ℂ} {b : punctured P} {c : punctured P'} {r : ℕ} {V : Variation (model P) r}
  {D : V.MonodromySplit (smooth P) (mark b)}
  {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s}

variable {r' : ℕ} {V' : Variation (model P') r'} {D' : V'.MonodromySplit (smooth P') (mark c)}
  {J' : LieIdeal ℂ (D'.movingLie ℂ)} {B' : Block D'.s}
  {hB : Supported D J B} {hJ : IsAtom J} {hC : Supported D' J' B'} {hL : IsAtom J'}
  {M : ℕ} {hM : ∀ g, levelFour D.moving.variation b (g^M) = 1}
  {hN : ∀ g, levelFour D'.moving.variation c (g^M) = 1}

open DyadicOrbit.MatrixRows Arithmetic
variable {Γ Γ' : Type} [Group Γ] [Group Γ']
    (φ : Γ →* Matrix (Fin D.s) (Fin D.s) ℤ_[2]) (ψ : Γ' →* Matrix (Fin D'.s) (Fin D'.s) ℤ_[2])
    (ι : ℚ_[2] →+* ℂ)

/-- There is no factor in the level or the field of definition coming from the
parameters of the correspondence. -/
theorem exact_intertwiner {T : M3 ℚ_[2]} (hm : 0 < M) (ht : T.det ≠ 0)
    (h : ∀ᶠ σ in fixing b, ∀ τ : baseAut c, σ.val = τ.val →
      MatchedPowers (hB.powerSystem hJ M hM) (hC.powerSystem hL M hN) T σ τ)
    (hQ : ∀ a ∈ P', IsAlgebraic ℚ a) (hc : IsAlgebraic ℚ c.val)
    (hx : ∀ g, InClosure ℚ_[2] (range (D.moving.variation.dyadicPi (mark b)))
      ((φ g).map (algebraMap ℤ_[2] ℚ_[2])))
    (hy : ∀ g, InClosure ℚ_[2] (range (D'.moving.variation.dyadicPi (mark c)))
      ((ψ g).map (algebraMap ℤ_[2] ℚ_[2])))
    {p : Γ} {q : Γ'} (hp : p ∈ PrincipalLevel.levelFour φ) (hq : q ∈ PrincipalLevel.levelFour ψ)
    {g : GalQ} {σ : baseAut b} {τ : baseAut c}
    (hσ : RiemannCover.Extends σ.val g) (hτ : RiemannCover.Extends τ.val g)
    (he : Implements D.moving.variation ι σ (inComplex φ ι p))
    (hf : Implements D'.moving.variation ι τ (inComplex ψ ι q)) :
    inComplex ψ ι q * across B B' (T.map ι) = across B B' (T.map ι) * inComplex φ ι p := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨n, hn, u, v, hu, e, eu, ev⟩ := paired_lift hQ hc hσ hτ s
  have ha := D.moving.variation.level_mem_generic (smooth P) (mark b) φ hx ι (p^n)
    ((PrincipalLevel.levelFour φ).pow_mem hp n)
  have hb := D'.moving.variation.level_mem_generic (smooth P') (mark c) ψ hy ι (q^n)
    ((PrincipalLevel.levelFour ψ).pow_mem hq n)
  rw [map_pow] at ha hb
  have eph : Implements D.moving.variation ι u ((inComplex φ ι p)^n) := by
    intro a
    rw [eu]
    exact he.pow n a
  have eqh : Implements D'.moving.variation ι v ((inComplex ψ ι q)^n) := by
    intro a
    rw [ev]
    exact hf.pow n a
  have hr := (hs u hu v e).intertwines hm ht ι ha hb eph eqh
  simp only [←pow_mul] at hr
  exact PrincipalLevel.intertwines_of_power (onIntegers ι) (onIntegers_injective ι)
    ((PrincipalLevel.mem_levelFour ψ q).mp hq) ((PrincipalLevel.mem_levelFour φ p).mp hp)
    (C:=φ p⁻¹) (by rw [←map_mul, mul_inv_cancel, map_one]) (by rw [←map_mul, inv_mul_cancel, map_one])
    (Nat.mul_pos hn (by decide : 0 < 6)) hr

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Local sections acting on the same moving variation -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PathCover RiemannCover Matrix CurveAction Filter Set
open HalfTurns Arithmetic DyadicOrbit.MatrixRows
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    {D : V.MonodromySplit (smooth P) y}
    {J K : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s}
    {h : (identityCover P).projection.Arithmetic} {hy : (model P).AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (D.moving.variation.dyadicPi y))
    {b c : punctured P}
    (hb : (model P).AlgebraicPoint (mark b)) (hc : (model P).AlgebraicPoint (mark c))
    (U : (identityCover P).projection.MarkedPair (mark b) y (S.curveMark hb))
    (U' : (identityCover P).projection.MarkedPair (mark c) y (S.curveMark hc))
    (γ : Path ((model P).point (mark b)) ((model P).point y))
    (δ : Path ((model P).point (mark c)) ((model P).point y))
    (ι : ℚ_[2] →+* ℂ)

theorem localAction_pair {hB : Supported D J B} {hJ : IsAtom J}
    {hC : Supported D K C} {hK : IsAtom K} {M : ℕ} (hm : 0 < M)
    {hM : ∀ g, levelFour (D.rebase (mark b)).moving.variation b (g^M) = 1}
    {hN : ∀ g, levelFour (D.rebase (mark c)).moving.variation c (g^M) = 1}
    {T : M3 ℚ_[2]} (ht : T.det ≠ 0)
    (ha : ∀ᶠ σ in fixing b, ∀ τ : baseAut c, σ.val = τ.val →
      MatchedPowers ((hB.rebase (mark b)).powerSystem hJ M hM)
        ((hC.rebase (mark c)).powerSystem hK M hN) T σ τ)
    {p : S.curveMark hb} {q : S.curveMark hc}
    (hp : p ∈ S.markFour hb U γ) (hq : q ∈ S.markFour hc U' δ) (e : p.val = q.val) :
    inComplex (S.localAction hc U' δ) ι q * across B C (T.map ι) =
      across B C (T.map ι) * inComplex (S.localAction hb U γ) ι p := by
  obtain ⟨σ, hσ, fσ⟩ := localAction_implements S hb U γ ι p
  obtain ⟨τ, hτ, fτ⟩ := localAction_implements S hc U' δ ι q
  have he := h.planePoint_algebraic hc
  change IsAlgebraic ℚ (planePoint ((identityCover P).projection.f (mark c))).val at he
  rw [identity_projection] at he
  refine exact_intertwiner (D:=D.rebase (mark b)) (D':=D.rebase (mark c))
    (hB:=hB.rebase (mark b)) (hC:=hC.rebase (mark c)) (τ:=τ)
    (S.localAction hb U γ) (S.localAction hc U' δ) ι hm ht ha h.punctures he
    ?_ ?_ (S.markFour_local hb U γ hp) (S.markFour_local hc U' δ hq) hσ (e.symm ▸ hτ) ?_ ?_
  · rw [D.rebase_dyadicPi]
    exact S.localAction_image hb U γ
  · rw [D.rebase_dyadicPi]
    exact S.localAction_image hc U' δ
  · unfold Implements
    rw [onLine_rebase]
    exact fσ
  · unfold Implements
    rw [onLine_rebase]
    exact fτ

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
