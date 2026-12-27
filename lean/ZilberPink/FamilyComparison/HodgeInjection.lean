import ZilberPink.ComparisonTraceAction
import ZilberPink.MRConjugation
import ZilberPink.MLSmooth
import ZilberPink.MUBracket
import ZilberPink.AAFEnd
import ZilberPink.ASNhood
import ZilberPink.YRFrozenFiltration
import ZilberPink.MultisectionMarking
import ZilberPink.GradingProjectorAction
import ZilberPink.GradingProjectorMarkTransport

/-!
# Dualizing a comparison of loop matrices

Use the trace pairings on the spans of the loop matrices. The
transpose of the comparison embeds the second span into the first.
It respects rational structure and conjugation by paired loops or
by elements of the joint generic Hodge group.
-/

namespace ZilberPink.Coordinates.Variation
open Set Function Matrix HodgeSum
noncomputable section

variable {A : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation A.M s} {z : A.X}
    {F : Mat r →ₗ[ℂ] Mat s}

private def traceTest (V : Variation A.M r) (z : A.X) (F : Mat r →ₗ[ℂ] Mat s) :
    Mat s →ₗ[ℂ] Module.Dual ℂ (V.loopSpan z) :=
  LinearMap.mk₂ ℂ (fun Y (X : V.loopSpan z) => (Y * F X.val).trace)
    (by intros; simp only [add_mul, trace_add])
    (by intros; simp only [smul_mul_assoc, trace_smul])
    (by intros; simp only [Submodule.coe_add, map_add, mul_add, trace_add])
    (by intros; simp only [Submodule.coe_smul, map_smul, mul_smul_comm, trace_smul])

private theorem trace_bijective (V : Variation A.M r) (z : A.X) :
    Bijective ((traceTest (A := A) V z LinearMap.id).comp (V.loopSpan z).subtype) := by
  have hi : Injective ((traceTest (A := A) V z LinearMap.id).comp (V.loopSpan z).subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro X hx
    apply Subtype.ext
    apply V.monodromy_trace_separates A.smooth z X.property
    rintro _ ⟨γ, rfl⟩
    exact LinearMap.congr_fun hx ⟨_, V.loop_mem_span z γ⟩
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hi⟩

namespace LoopMap

variable (h : V.LoopMap W z F)

private def duality (V : Variation A.M r) (z : A.X) : V.loopSpan z ≃ₗ[ℂ] Module.Dual ℂ (V.loopSpan z) :=
  LinearEquiv.ofBijective _ (trace_bijective (A := A) V z)

/-- The transpose on the spans is extended to all matrices using
the trace pairing with the image of the source span. -/
def dualLift (_h : V.LoopMap W z F) : Mat s →ₗ[ℂ] Mat r :=
  (V.loopSpan z).subtype.comp ((duality (A := A) V z).symm.toLinearMap.comp (traceTest (A := A) V z F))

theorem dualLift_mem (Y : Mat s) : h.dualLift (A := A) Y ∈ V.loopSpan z :=
  ((duality (A := A) V z).symm (traceTest (A := A) V z F Y)).property

theorem dualLift_trace (Y : Mat s) {X : Mat r} (hx : X ∈ V.loopSpan z) :
    (h.dualLift (A := A) Y * X).trace = (Y * F X).trace :=
  LinearMap.congr_fun ((duality (A := A) V z).apply_symm_apply (traceTest (A := A) V z F Y)) ⟨X, hx⟩

private theorem dualLift_unique (Y : Mat s) {T : Mat r} (ht : T ∈ V.loopSpan z)
    (he : ∀ γ : Path (A.M.point z) (A.M.point z), (T * (V.transportChange γ).l).trace =
      (Y * (W.transportChange γ).l).trace) : h.dualLift (A := A) Y = T := by
  apply sub_eq_zero.mp
  apply V.monodromy_trace_separates A.smooth z ((V.loopSpan z).sub_mem (h.dualLift_mem Y) ht)
  rintro _ ⟨γ, rfl⟩
  rw [sub_mul, trace_sub, h.dualLift_trace Y (V.loop_mem_span z γ), h γ, he, sub_self]

theorem dualLift_injOn : InjOn (h.dualLift (A := A)) (W.loopSpan z) := by
  intro X hx Y hy he
  apply sub_eq_zero.mp
  apply W.monodromy_trace_separates A.smooth z ((W.loopSpan z).sub_mem hx hy)
  rintro _ ⟨γ, rfl⟩
  rw [← h γ, ← h.dualLift_trace (X-Y) (V.loop_mem_span z γ), map_sub, he, sub_self, zero_mul, trace_zero]

private theorem trace_map_mul {n : ℕ} (σ : ℂ ≃+* ℂ) (T : Mat n) (e : RationalChange n) :
    (T.map σ * e.l).trace = σ (T * e.l).trace := by
  rw [← e.map_l_aut σ, ← Matrix.map_mul]
  rw [e.map_l_aut]
  exact (AddMonoidHom.map_trace σ (T * e.l)).symm

theorem dualLift_map (σ : ℂ ≃+* ℂ) (Y : Mat s) :
    h.dualLift (A := A) (Y.map σ) = (h.dualLift (A := A) Y).map σ := by
  refine h.dualLift_unique _ (h.rational σ (h.dualLift_mem Y)).1 fun γ => ?_
  rw [trace_map_mul, trace_map_mul, h.dualLift_trace Y (V.loop_mem_span z γ), h γ]

private theorem trace_conjugate {n : ℕ} (Z X Y : Mat n) :
    ((Z * X * Z⁻¹) * Y).trace = (X * (Z⁻¹ * Y * Z)).trace := by
  rw [mul_assoc Z X, mul_assoc Z, trace_mul_comm Z]
  simp only [mul_assoc]

private theorem dualLift_conjugate {B : Mat r} {C : Mat s}
    (hf : ∀ X ∈ V.loopSpan z, B * X * B⁻¹ ∈ V.loopSpan z)
    (hg : ∀ X ∈ V.loopSpan z, B⁻¹ * X * B ∈ V.loopSpan z ∧ F (B⁻¹ * X * B) = C⁻¹ * F X * C)
    (Y : Mat s) : h.dualLift (A := A) (C * Y * C⁻¹) = B * h.dualLift (A := A) Y * B⁻¹ := by
  refine h.dualLift_unique _ (hf _ (h.dualLift_mem Y)) fun γ => ?_
  obtain ⟨hm, he⟩ := hg _ (V.loop_mem_span z γ)
  rw [trace_conjugate, trace_conjugate, h.dualLift_trace Y hm, he, h γ]

theorem dualLift_hodge (hw : V.weight = W.weight) {B : Mat r} {C : Mat s}
    (hu : block B C ∈ (V.directSum W hw).genericGroup z) (Y : Mat s) :
    h.dualLift (A := A) (C * Y * C⁻¹) = B * h.dualLift (A := A) Y * B⁻¹ := by
  have H := (V.directSum W hw).rational_genericGroup A.smooth z
  have hd := H.det_ne hu
  rw [block_det, mul_ne_zero_iff] at hd
  have hi := H.inv_mem hu
  rw [block_inv hd.1 hd.2] at hi
  apply h.dualLift_conjugate (fun _ ht => (h.equivariant hw A.smooth hu ht).1) _ Y
  intro X hx
  simpa only [B.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hd.1),
    C.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hd.2)] using h.equivariant hw A.smooth hi hx

private theorem loop_conjugate (γ : Path (A.M.point z) (A.M.point z)) (X : Mat r) (hx : X ∈ V.loopSpan z) :
    (V.transportChange γ).l * X * (V.transportChange γ.symm).l ∈ V.loopSpan z := by
  induction hx using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨_, ⟨δ, rfl⟩, rfl⟩ := ht
    simpa only [transportChange_trans_mul, RationalChange.mul_l] using V.loop_mem_span z (γ.symm.trans (δ.trans γ))
  | zero => simp
  | add _ _ _ _ hl hr => simpa only [mul_add, add_mul] using (V.loopSpan z).add_mem hl hr
  | smul c _ _ hl => simpa only [Matrix.mul_smul, Matrix.smul_mul] using (V.loopSpan z).smul_mem c hl

open private act_loop from ZilberPink.ComparisonTraceAction

theorem dualLift_loop (γ : Path (A.M.point z) (A.M.point z)) (Y : Mat s) :
    let B := (V.transportChange γ).l
    let C := (W.transportChange γ).l
    h.dualLift (A := A) (C * Y * C⁻¹) = B * h.dualLift (A := A) Y * B⁻¹ := by
  have hv (δ : Path (A.M.point z) (A.M.point z)) : (V.transportChange δ).l⁻¹ = (V.transportChange δ.symm).l :=
    (Matrix.inv_eq_right_inv (V.transportChange δ).lv).trans (V.transportChange_symm_l δ).symm
  have hw (δ : Path (A.M.point z) (A.M.point z)) : (W.transportChange δ).l⁻¹ = (W.transportChange δ.symm).l :=
    (Matrix.inv_eq_right_inv (W.transportChange δ).lv).trans (W.transportChange_symm_l δ).symm
  apply h.dualLift_conjugate _ _ Y
  · intro X hx
    rw [hv]
    exact loop_conjugate γ X hx
  intro X hx
  rw [hv, hw]
  exact ⟨by simpa only [Path.symm_symm] using loop_conjugate γ.symm X hx,
    by simpa only [hv, hw, Path.symm_symm] using act_loop h γ.symm hx⟩

end LoopMap
end
end ZilberPink.Coordinates.Variation

/-!
## A rational inclusion respecting both transport and the Hodge filtration

The inclusion uses a single rational matrix in a reference marking.
It intertwines every based loop and the Hodge tori transported along
every path to that marking. In particular it is strict on every
filtration and gives a local Hodge subobject.
-/

namespace ZilberPink.Coordinates.Variation
open Set Function Matrix HodgeSum EndHodge
noncomputable section

variable {A : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation A.M s) (z : A.X)

/-- A flat injective rational map of weight zero systems, specified
in the marking at `z`. No equality of polarizations is required. -/
structure RationalHodgeInjection where
  sourceWeight : V.weight = 0
  targetWeight : W.weight = 0
  matrix : Matrix (Fin s) (Fin r) ℂ
  rational : ∀ σ : ℂ ≃+* ℂ, matrix.map σ = matrix
  injective : Injective matrix.mulVec
  loops : ∀ γ : Path (A.M.point z) (A.M.point z),
    matrix * (V.transportChange γ).l = (W.transportChange γ).l * matrix
  torus : ∀ {x : A.X} (γ : Path (A.M.point x) (A.M.point z)),
    WeightZeroMap matrix V.label (V.transportedFrame γ).val W.label (W.transportedFrame γ).val

variable {V W z}

namespace RationalHodgeInjection
variable (h : V.RationalHodgeInjection W z) {x y : A.X}

theorem entries (i j) : ∃ q : ℚ, (q:ℂ) = h.matrix i j :=
  rational_of_fixed fun σ => congrFun (congrFun (h.rational σ) i) j

theorem step_iff (γ : Path (A.M.point x) (A.M.point z)) (p : ℤ) (v : Vec r) :
    h.matrix.mulVec v ∈ step W.label (W.transportedFrame γ).val p ↔
      v ∈ step V.label (V.transportedFrame γ).val p :=
  (h.torus γ).injective_step_iff (V.transportedFrame γ).property (W.transportedFrame γ).property h.injective p v

include h in
theorem subobject : W.LocalHodgeSubobject V := by
  apply W.subobject_of_transported V (h.targetWeight.trans h.sourceWeight.symm) A.smooth z
    h.matrix h.rational h.injective
  intro x γ t ht
  simpa only [h.sourceWeight, h.targetWeight] using h.torus γ t ht

include h in
theorem loopInclusion : W.LoopInclusion V z := by
  refine ⟨h.matrix, h.injective, fun g => ?_⟩
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  exact (h.loops γ).symm

/-- Express the inclusion in the marking at the start of the path. -/
def along (γ : Path (A.M.point x) (A.M.point z)) : Matrix (Fin s) (Fin r) ℂ :=
  (W.transportChange γ).v * h.matrix * (V.transportChange γ).l

theorem along_transport (γ : Path (A.M.point x) (A.M.point z))
    (δ : Path (A.M.point y) (A.M.point z)) (p : Path (A.M.point x) (A.M.point y)) :
    h.along δ * (V.transportChange p).l = (W.transportChange p).l * h.along γ := by
  have ht := h.loops (γ.symm.trans (p.trans δ))
  simp only [transportChange_trans_mul, transportChange_symm, RationalChange.mul_l, RationalChange.inv_l] at ht
  have he := congrArg (fun T => (W.transportChange δ).v * T * (V.transportChange γ).l) ht
  simp only [← Matrix.mul_assoc, (W.transportChange δ).vl, Matrix.one_mul] at he
  simpa only [along, Matrix.mul_assoc, (V.transportChange γ).vl, Matrix.mul_one] using he

theorem along_independent (γ δ : Path (A.M.point x) (A.M.point z)) : h.along γ = h.along δ := by
  simpa using h.along_transport δ γ (Path.refl _)

theorem along_rational (γ : Path (A.M.point x) (A.M.point z)) (σ : ℂ ≃+* ℂ) :
    (h.along γ).map σ = h.along γ := by
  unfold along
  rw [Matrix.map_mul, Matrix.map_mul, h.rational, (V.transportChange γ).map_l_aut,
    show (W.transportChange γ).v.map σ = (W.transportChange γ).v from ((W.transportChange γ)⁻¹).map_l_aut σ]

theorem along_injective (γ : Path (A.M.point x) (A.M.point z)) : Injective (h.along γ).mulVec := by
  intro v w he
  apply (V.transportChange γ).flatEquiv.injective
  apply h.injective
  apply (W.transportChange γ).flatEquiv.symm.injective
  change (W.transportChange γ).v.mulVec (h.matrix.mulVec ((V.transportChange γ).l.mulVec v)) =
    (W.transportChange γ).v.mulVec (h.matrix.mulVec ((V.transportChange γ).l.mulVec w))
  simpa only [mulVec_mulVec, along, Matrix.mul_assoc] using he

theorem along_torus (γ : Path (A.M.point x) (A.M.point z)) :
    WeightZeroMap (h.along γ) V.label (V.H x x) W.label (W.H x x) := by
  intro t ht
  have he := h.torus γ t ht
  have hv := V.transported_torus_eq γ t
  have hw := W.transported_torus_eq γ t
  rw [h.sourceWeight] at hv
  rw [h.targetWeight] at hw
  rw [hv, hw] at he
  have h' := congrArg (fun T => (W.transportChange γ).v * T * (V.transportChange γ).l) he
  simp only [← Matrix.mul_assoc, (W.transportChange γ).vl, Matrix.one_mul] at h'
  simpa only [along, Matrix.mul_assoc, (V.transportChange γ).vl, Matrix.mul_one] using h'

end RationalHodgeInjection

/-- Embedding a faithful bracket in the loop span converts a
comparison of loop matrices into a rational Hodge inclusion. -/
theorem LoopMap.injection_of_bracket {F : Mat r →ₗ[ℂ] Mat s}
    (h : V.LoopMap W z F) (hv : V.weight = 0) (hw : W.weight = 0)
    (I : Matrix (Fin (s * s)) (Fin s) ℂ) (hi : Injective I.mulVec)
    (hr : ∀ σ : ℂ ≃+* ℂ, I.map σ = I)
    (hm : ∀ v, unpack (I.mulVec v) ∈ W.loopSpan z)
    (hl : ∀ γ : Path (A.M.point z) (A.M.point z),
      I * (W.transportChange γ).l = action (W.transportChange γ).l * I)
    (ht : ∀ {x : A.X} (δ : Path (A.M.point x) (A.M.point z)) t, t ≠ 0 →
      let C := torusOperator 0 W.label (W.transportedFrame δ).val t
      I * C = action C * I) :
    Nonempty (W.RationalHodgeInjection (A := A) V.endomorphisms z) := by
  let G := h.dualLift (A := A)
  let f := (unpackEquiv r).symm.toLinearMap.comp (G.comp ((unpackEquiv s).toLinearMap.comp I.mulVecLin))
  let T := LinearMap.toMatrix' f
  have he (v : Vec s) : T.mulVec v = pack (G (unpack (I.mulVec v))) := LinearMap.toMatrix'_mulVec f v
  have hrat (σ : ℂ ≃+* ℂ) : T.map σ = T := by
    ext i j
    let X := unpack (I.mulVec (Pi.single j 1))
    have hX : X.map σ = X := by
      unfold X
      rw [Matrix.mulVec_single_one]
      ext u v
      exact congrFun (congrFun (hr σ) (Segre.index u v)) j
    have hh := h.dualLift_map (A := A) σ X
    rw [hX] at hh
    exact congrFun (congrArg pack hh.symm) i
  have hinj : Injective T.mulVec := by
    intro v w hh
    rw [he, he] at hh
    exact hi ((unpackEquiv s).injective (h.dualLift_injOn (hm v) (hm w) ((unpackEquiv r).symm.injective hh)))
  have him (B : Mat r) (C : Mat s) (hI : I * C = action C * I)
      (hG : ∀ Y, G (C * Y * C⁻¹) = B * G Y * B⁻¹) : T * C = action B * T := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← mulVec_mulVec, ← mulVec_mulVec, he, he, mulVec_mulVec, hI, ← mulVec_mulVec]
    apply (unpackEquiv r).injective
    change unpack (pack (G (unpack ((pair C C⁻¹).mulVec (I.mulVec v))))) =
      unpack ((pair B B⁻¹).mulVec (pack (G (unpack (I.mulVec v)))))
    rw [unpack_pack, unpack_mulVec, unpack_mulVec, unpack_pack, hG]
  refine ⟨⟨hw, rfl, T, hrat, hinj, fun γ => ?_, fun {x} δ t h₀ => ?_⟩⟩
  · rw [V.end_transport γ]
    exact him _ _ (hl γ) (h.dualLift_loop γ)
  · change T * _ = torusOperator 0 (EndHodge.label V.label) (V.endomorphisms.transportedFrame δ).val t * T
    rw [V.endTorus_eq δ h₀]
    have hh := V.joint_transported_torus W (hv.trans hw.symm) δ h₀
    simp only [hw] at hh
    exact him _ _ (ht δ t h₀) (h.dualLift_hodge _ hh)

end
end ZilberPink.Coordinates.Variation

/-!
## Retraction of a rational Hodge injection

The polarization on the ambient system gives a canonical projector
onto the given image. Its uniqueness shows that the same projector
works for every transported splitting and for all based loops.
The resulting splitting is over the rationals.
-/

namespace ZilberPink.Coordinates.Variation.RationalHodgeInjection
open Set Function Matrix GradingProjector
noncomputable section

variable {A : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation A.M s} {z : A.X}
    (h : V.RationalHodgeInjection W z)

private theorem projector_at {x : A.X} (γ : Path (A.M.point x) (A.M.point z)) :
    ∃ P : Projector (W.Q z) h.matrix.mulVecLin.range,
      ∀ t ≠ 0, Commute P.val (torusOperator 0 W.label (W.transportedFrame γ).val t) := by
  have hp := W.polarized_transportedFrame γ
  rw [h.targetWeight] at hp
  apply exists_projector hp
  · rintro σ _ ⟨u, rfl⟩
    refine ⟨σ ∘ u, funext fun i => ?_⟩
    have he : σ (h.matrix.mulVec u i) = (h.matrix.map σ).mulVec (σ ∘ u) i := σ.toRingHom.map_mulVec _ _ _
    rw [h.rational] at he
    exact he.symm
  rintro t ht _ ⟨u, rfl⟩
  refine ⟨(torusOperator 0 V.label (V.transportedFrame γ).val t).mulVec u, ?_⟩
  change h.matrix.mulVec _ = (torusOperator 0 W.label (W.transportedFrame γ).val t).mulVec (h.matrix.mulVec u)
  rw [mulVec_mulVec, mulVec_mulVec, h.torus γ t ht]

private theorem projector_loop (P : Projector (W.Q z) h.matrix.mulVecLin.range)
    (γ : Path (A.M.point z) (A.M.point z)) : Commute P.val (W.transportChange γ).l := by
  let e := W.transportChange γ
  let U := h.matrix.mulVecLin.range
  have he : e.l.mulVec '' (U : Set (Vec s)) = U := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨(V.transportChange γ).l.mulVec v, ?_⟩
      change h.matrix.mulVec _ = e.l.mulVec (h.matrix.mulVec v)
      rw [mulVec_mulVec, mulVec_mulVec, h.loops]
    rintro _ ⟨v, rfl⟩
    refine ⟨h.matrix.mulVec ((V.transportChange γ).v.mulVec v), ⟨_, rfl⟩, ?_⟩
    change (W.transportChange γ).l.mulVec _ = h.matrix.mulVec v
    rw [mulVec_mulVec, ← h.loops, mulVec_mulVec, Matrix.mul_assoc, RationalChange.lv, Matrix.mul_one]
  have hp := W.polarized z z (W.covers z)
  rw [h.targetWeight] at hp
  have hh := P.unique (P.transport e (W.transportChange_isometry γ) he) hp
  change P.val = e.l * P.val * e.v at hh
  change P.val * e.l = e.l * P.val
  conv_lhs => rw [hh, Matrix.mul_assoc, e.vl, Matrix.mul_one]

theorem exists_retraction : ∃ T : MTQuotient s r, T.sectionMap = h.matrix ∧
    Adj (W.Q z) (h.matrix * T.q) ∧
    (∀ γ : Path (A.M.point z) (A.M.point z),
      T.q * (W.transportChange γ).l = (V.transportChange γ).l * T.q) ∧
    ∀ x (γ : Path (A.M.point x) (A.M.point z)),
      T.Compatible 0 W.label (W.transportedFrame γ).val V.label (V.transportedFrame γ).val := by
  obtain ⟨P, _⟩ := h.projector_at (Path.refl (A.M.point z))
  obtain ⟨L, hL⟩ := h.matrix.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.injective)
  let q := LinearMap.toMatrix' L * P.val
  have hh (v : Vec r) : L (h.matrix.mulVec v) = v := LinearMap.congr_fun hL v
  have hr : q * h.matrix = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    unfold q
    rw [← mulVec_mulVec, ← mulVec_mulVec, P.fixes (h.matrix.mulVec v) ⟨v, rfl⟩, LinearMap.toMatrix'_mulVec, hh, one_mulVec]
  have hq : h.matrix * q = P.val := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨u, hu⟩ := P.lands v
    change h.matrix.mulVec u = P.val.mulVec v at hu
    unfold q
    rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← hu, hh]
  have hcancel {X Y : Matrix (Fin r) (Fin s) ℂ} (he : h.matrix * X = h.matrix * Y) : X = Y := by
    simpa only [← Matrix.mul_assoc, hr, Matrix.one_mul] using congrArg (fun Z => q * Z) he
  have hrat (σ : ℂ ≃+* ℂ) : q.map σ = q := by
    have he : (h.matrix * q).map σ = P.val.map σ := congrArg (fun Z : Mat s => Z.map σ) hq
    rw [Matrix.map_mul, h.rational, P.rational, ← hq] at he
    exact hcancel he
  have hproj (B : Mat r) (C : Mat s) (he : h.matrix * B = C * h.matrix) (hp : Commute P.val C) :
      q * C = B * q := by
    apply hcancel
    rw [← Matrix.mul_assoc, hq, ← Matrix.mul_assoc, he, Matrix.mul_assoc, hq, hp.eq]
  refine ⟨⟨q, h.matrix, hr, hrat, h.rational⟩, rfl, ?_, fun γ => hproj _ _ (h.loops γ) (h.projector_loop P γ), ?_⟩
  · change Adj _ (h.matrix * q)
    rw [hq]
    exact P.adj
  intro x γ t ht
  obtain ⟨T, hT⟩ := h.projector_at γ
  have hp := W.polarized_transportedFrame γ
  rw [h.targetWeight] at hp
  apply hproj _ _ (h.torus γ t ht)
  rw [P.unique T hp]
  exact hT t ht

private theorem integral_mul {i j k : ℕ} {T : Matrix (Fin i) (Fin j) ℂ} {S : Matrix (Fin j) (Fin k) ℂ}
    (ht : FixedSpan.Integral T) (hs : FixedSpan.Integral S) : FixedSpan.Integral (T * S) := by
  choose u hu using ht
  choose v hv using hs
  intro a b
  exact ⟨∑ t, u a t * v t b, by simp only [Int.cast_sum, Int.cast_mul, hu, hv, Matrix.mul_apply]⟩

/-- One nonzero integer clears every transported matrix of this particular
inclusion. The integer may depend on the systems and the inclusion. -/
theorem integral_multiple : ∃ d : ℤ, d ≠ 0 ∧
    ∀ x (γ : Path (A.M.point x) (A.M.point z)), FixedSpan.Integral ((d:ℂ) • h.along γ) := by
  choose q hq using h.entries
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : Fin s × Fin r => q ij.1 ij.2)
  have hi : FixedSpan.Integral (((d:ℤ):ℂ) • h.matrix) := by
    intro i j
    obtain ⟨k, hk⟩ := hd (i, j)
    have he : (k:ℚ) = (d:ℤ) * q i j := by simpa [zsmul_eq_mul] using hk
    refine ⟨k, ?_⟩
    change (k:ℂ) = ((d:ℤ):ℂ) * h.matrix i j
    rw [← hq]
    exact_mod_cast he
  refine ⟨d, nonZeroDivisors.ne_zero d.property, fun x γ => ?_⟩
  rw [along, ← Matrix.smul_mul, ← Matrix.mul_smul]
  exact integral_mul (integral_mul (W.transportChange_integral γ).2 hi) (V.transportChange_integral γ).1

end
end ZilberPink.Coordinates.Variation.RationalHodgeInjection
