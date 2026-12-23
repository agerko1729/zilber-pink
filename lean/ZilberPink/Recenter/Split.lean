import ZilberPink.GaugeRigidityFactor
import ZilberPink.Recenter.Equations
import ZilberPink.FlagJets.Arithmetic

/-!
# The moving adjoint on a curve with the same generic group and monodromy Lie algebra
-/

/-!
## Restricting a marked monodromy splitting

If the marked generic group and monodromy Lie algebra are retained
under pullback, the two embeddings may be kept unchanged. Returning
to reference markings on the source conjugates the local matrices
by the subsystem transports.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Variation Matrix EndHodge
noncomputable section

variable {A B : ModelObj} {r s : ℕ} {V : Variation B.M r} {E : IntegralEmbedding (r*r) s}
    (S : V.endomorphisms.Subsystem E) (z : B.X)

private theorem reference_acts (i : B.X) :
    E.A * (S.variation.referenceTransport z i).l = action (V.referenceTransport z i).l * E.A ∧
    E.A * (S.variation.referenceTransport z i).v = action (V.referenceTransport z i).v * E.A := by
  by_cases h : i = z
  · subst i
    simp only [referenceTransport_self, RationalChange.one_l,
      show (1 : RationalChange s).v = 1 from rfl, show (1 : RationalChange r).v = 1 from rfl,
      action_one, Matrix.mul_one, Matrix.one_mul, and_self]
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point i) (B.M.point z)
  have h₁ := S.intertwine_transport γ
  have h₂ := S.intertwine_transport γ.symm
  rw [V.end_transport] at h₁ h₂
  rw [transportChange_symm_l, transportChange_symm_l] at h₂
  simp only [referenceTransport, if_neg h]
  exact ⟨h₁, h₂⟩

private theorem based_change {i j x : B.X} (hi : x ∈ V.connectedPatch i) (hj : x ∈ V.connectedPatch j) :
    ((V.based B.smooth z).transition hi hj).l = (V.referenceTransport z i).l *
      (V.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj)).l *
        (V.referenceTransport z j).v := by
  change (((V.originalLattice z).variation B.smooth).transition hi hj).l = _
  rw [(V.originalLattice z).transition_eq]
  simp only [ReferenceLattice.marking, show (V.originalLattice z).e = 1 from rfl, one_mul,
    RationalChange.mul_l, RationalChange.inv_l]

private theorem based_acts {i j x : B.X} (hi : x ∈ V.connectedPatch i) (hj : x ∈ V.connectedPatch j) :
    E.A * ((S.variation.based B.smooth z).transition hi hj).l =
      ((V.based B.smooth z).endomorphisms.transition hi hj).l * E.A := by
  have he := S.intertwine_change (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj)
  have hm : E.A * (S.variation.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj)).l =
      action (V.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj)).l * E.A :=
    he.trans (congrArg (· * E.A) (V.endomorphism_change _ _))
  have h := (V.based B.smooth z).endomorphism_change hi hj
  change ((V.based B.smooth z).endomorphisms.transition hi hj).l = _ at h
  rw [h, based_change z hi hj, based_change (V := S.variation) z hi hj, action_mul, action_mul]
  simp only [← Matrix.mul_assoc]
  rw [(reference_acts S z i).1, Matrix.mul_assoc _ E.A, hm, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ E.A, (reference_acts S z j).2, ← Matrix.mul_assoc]

private theorem torus_left {n : ℕ} (w : ℤ) (a : Fin n → ℤ) (T : RationalChange n)
    (U : Mat n) (t : ℂ) :
    torusOperator w a (T.l * U) t = T.l * torusOperator w a U t * T.v := by
  simp only [torusOperator, Matrix.mul_inv_rev, inv_eq_right_inv T.lv, mul_assoc]

def basedEnd : (V.based B.smooth z).endomorphisms.Subsystem E where
  weight := rfl
  label := S.label
  H := (S.variation.based B.smooth z).H
  basis i t hi := ((S.variation.based B.smooth z).polarized i t hi).basis
  compatible i x hi t ht := by
    have hv := V.connectedPatch_subset i hi
    have hb := (V.polarized i x hv).basis
    have hm := S.compatible i x hv t ht
    change E.A * torusOperator 0 S.label (S.H i x) t =
      torusOperator 0 (label V.label) (action (V.H i x)) t * E.A at hm
    rw [← action_torusOperator V.weight _ hb ht] at hm
    change E.A * torusOperator 0 S.label ((S.variation.based B.smooth z).H i x) t =
      torusOperator 0 (label V.label) (action ((V.based B.smooth z).H i x)) t * E.A
    rw [← action_torusOperator V.weight _ ((V.based B.smooth z).polarized i x hi).basis ht,
      V.based_H, S.variation.based_H, torus_left, torus_left, show S.variation.H i x = S.H i x from rfl,
      action_mul, action_mul]
    simp only [← Matrix.mul_assoc]
    rw [(reference_acts S z i).1, Matrix.mul_assoc _ E.A, hm, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ E.A, (reference_acts S z i).2, ← Matrix.mul_assoc]
  invariant i j x hi hj u hu := by
    obtain ⟨v, rfl⟩ := hu
    change ((V.based B.smooth z).endomorphisms.transition hi hj).l.mulVec (E.A.mulVec v) ∈ E.space
    rw [mulVec_mulVec, ← based_acts S z hi hj, ← mulVec_mulVec]
    exact E.mem_space _

theorem basedEnd_change {i j x : B.X} (hi : x ∈ V.connectedPatch i) (hj : x ∈ V.connectedPatch j) :
    ((basedEnd S z).variation.transition hi hj).l = (S.variation.referenceTransport z i).l *
      (S.variation.transition (V.connectedPatch_subset i hi) (V.connectedPatch_subset j hj)).l *
        (S.variation.referenceTransport z j).v := by
  rw [← based_change (V := S.variation) z hi hj]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply E.injective
  simp only [mulVec_mulVec]
  rw [based_acts S z hi hj]
  exact congrArg (fun T => Matrix.mulVec T v) ((basedEnd S z).intertwine_change hi hj)

variable {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

def pullEnd : (V.pullback hf).endomorphisms.Subsystem E where
  weight := rfl
  label := S.label
  H i x := S.H (f i) (f x)
  basis _ _ h := S.basis _ _ h
  compatible _ _ h := S.compatible _ _ h
  invariant _ _ _ h g := S.invariant _ _ _ h g

theorem pullEnd_variation : (pullEnd S hf).variation = S.variation.pullback hf := rfl

private theorem based_monodromy_at (x : B.X) :
    (V.based B.smooth z).algebraicMonodromy x = V.algebraicMonodromy z := by
  let W := V.based B.smooth z
  obtain ⟨γ, hγ⟩ := V.exists_referenceTransport z x
  have he : W.transportChange γ = 1 := by
    have ht := (V.originalLattice z).transportChange B.smooth γ
    change W.transportChange γ = (1 * V.referenceTransport z z) * V.transportChange γ *
      (1 * V.referenceTransport z x)⁻¹ at ht
    simpa [hγ] using ht
  have ha := W.transport_maps_algebraicMonodromy γ
  have hb := W.transport_maps_algebraicMonodromy γ.symm
  have hi : (1 : RationalChange r).act = id := by
    funext T
    change 1 * T * 1 = T
    rw [one_mul, mul_one]
  rw [he, hi] at ha
  rw [W.transportChange_symm, he, inv_one, hi] at hb
  exact (Set.Subset.antisymm ha hb).trans (V.based_algebraicMonodromy B.smooth z)

variable {z} (D : V.MonodromySplit B.smooth z) (c : A.X)
local notation "U" => V.based B.smooth z
local notation "W" => Variation.pullback U hf

/-- Keep the embeddings and labels of both subsystems. Use the
based variation so the source mark need not map to z. -/
def pullSplit (hg : (W).genericGroup c = (U).genericGroup (f c))
    (hm : lieSpace ((W).rational_algebraicMonodromy c) = lieSpace ((U).rational_algebraicMonodromy (f c))) :
    (W).MonodromySplit A.smooth c := by
  let X := basedEnd (B := A) (pullEnd D.moving hf) c
  let Y := basedEnd (B := A) (pullEnd D.fixed hf) c
  have he : D.E.space = (W).monodromySpace c := by
    rw [D.monodromy, monodromySpace, monodromySpace, lieSubspace, lieSubspace, hm]
    have ht := based_monodromy_at (V := V) z (f c)
    exact congrArg subspace (SetLike.coe_injective (congrArg lie ht.symm))
  have hu : D.E.space ⊔ D.F.space = lieSubspace ((W).rational_genericGroup A.smooth c) := by
    rw [D.full, lieSubspace, lieSubspace]
    have ht := hg.trans (V.based_genericGroup_at B.smooth z (f c))
    exact congrArg subspace (SetLike.coe_injective (congrArg lie ht.symm))
  exact ⟨D.s, D.t, D.E, D.F, X, Y, D.disjoint, he, hu,
    Y.period_zero_of_disjoint (A.M.fixedPart A.smooth) (le_sup_right.trans hu.le) (he ▸ D.disjoint)⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Visibility after restriction with unchanged monodromy

A simple ideal invisible in the pullback consists of vectors of
type (0, 0) at the mark. The same ideal is invisible in the ambient
system at the image mark. Transport returns it to the original
marking, where it vanishes if the ambient splitting is visible.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Matrix Variation PlaneVariation
noncomputable section

variable {A B : ModelObj} {r : ℕ} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    {V : Variation B.M r} {z : B.X} (D : V.MonodromySplit B.smooth z) (c : A.X)
variable (hg : ((V.based B.smooth z).pullback hf).genericGroup c = (V.based B.smooth z).genericGroup (f c))
    (hm : lieSpace (((V.based B.smooth z).pullback hf).rational_algebraicMonodromy c) = lieSpace ((V.based B.smooth z).rational_algebraicMonodromy (f c)))

theorem split_H (a : A.X) : (pullSplit (A := A) (B := B) hf D c hg hm).moving.variation.H c a = D.moving.variation.H (f c) (f a) := by
  let R := (pullEnd (A := A) (B := B) D.moving hf).variation
  change (R.based A.smooth c).H c a = R.H c a
  rw [based_H, referenceTransport_self, RationalChange.one_l, one_mul]

private def atPoint (x : B.X) : (V.based B.smooth z).MonodromySplit B.smooth x :=
  pullSplit (A := B) (B := B) B.M.regular_id D x rfl rfl

theorem pullSplit_visible (hi : D.flatIdeal = ⊥) : (pullSplit (A := A) (B := B) hf D c hg hm).flatIdeal = ⊥ := by
  let x := f c
  let G := atPoint D x
  let R := D.moving.variation
  have he (a : B.X) : G.moving.variation.H x a = R.H x a :=
    split_H (A := B) (B := B) B.M.regular_id D x rfl rfl a
  have hh : (pullSplit (A := A) (B := B) hf D c hg hm).flatIdeal ≤ G.flatIdeal := by
    apply (G.le_flatIdeal_iff _).mpr
    intro v hv
    have hw := (pullSplit (A := A) (B := B) hf D c hg hm).flatIdeal_piece_zero (x := v) hv
    rw [split_H hf D c hg hm c] at hw
    rw [he]
    exact hw
  apply bot_unique
  intro y hy
  obtain ⟨v, rfl⟩ := (pullSplit (A := A) (B := B) hf D c hg hm).movingLieEquiv ℂ |>.surjective y
  have ht : G.movingLieEquiv ℂ v ∈ G.flatIdeal := hh hy
  have ha := (G.mem_flatIdeal_iff v).mp ht
  change B.M.Near x (fun y => D.E.adjointMap ℂ v ∈ parabolicSpace R.label (G.moving.variation.H x y)) at ha
  simp only [he] at ha
  obtain ⟨γ, _⟩ := R.exists_referenceTransport z x
  let e := R.transportChange γ
  have hb := (R.flatFlagGerm_along B.smooth γ _).mp ha
  have hc : e.act (D.E.adjointMap ℂ v) = D.E.adjointMap ℂ (e.l.mulVec v) := by
    change e.l * D.E.adjointMap ℂ v * e.v = _
    rw [← D.flat_bracket γ v, mul_assoc, e.lv, mul_one]
  rw [hc] at hb
  have hd := (D.mem_flatIdeal_iff _).mpr hb
  rw [hi] at hd
  have hz : e.l.mulVec v = 0 := (D.movingLieEquiv ℂ).injective (hd.trans (map_zero _).symm)
  have hv : v = 0 := by
    simpa only [mulVec_mulVec, e.vl, one_mulVec, mulVec_zero] using congrArg e.v.mulVec hz
  rw [hv, map_zero]
  rfl

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Arithmetic moving Lie systems on the encoding arc

Retain the original integral bracket when passing to the moving
system of the restricted variation. The inverse of a single comparison
matrix at zero normalizes both the flag jets and the bracket.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Fuchsian FilteredLine AffineLine Matrix Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r s : ℕ} {E : IntegralEmbedding (r*r) s}

section
variable {V : Variation (AffineLine.model P) r} (S : V.endomorphisms.Subsystem E)
    (z : Space P) {A : ℂ → Mat s}
local notation "Y" => basedEnd (B := LineProduct.base P) S z

private def toBased (C : Realization S.variation A) : Realization (Y).variation A where
  C i t := C.C i t * (S.variation.referenceTransport z i).v
  det i := by
    rw [det_mul]
    exact mul_ne_zero (C.det i) (S.variation.referenceTransport z i).reverse.det_left_ne_zero
  equation i := by
    simpa only [mul_assoc] using (C.equation i).mul_const (S.variation.referenceTransport z i).v
  overlap i := by
    refine (C.overlap i).mono fun j h hj => ?_
    have he := h (V.connectedPatch_subset i hj)
    rw [basedEnd_change (B := LineProduct.base P) S z (V.mem_connectedPatch j) hj,
      ← mul_assoc, ← mul_assoc, mul_assoc (C.C j _) _ (S.variation.referenceTransport z j).l,
      (S.variation.referenceTransport z j).vl, mul_one, he]

private def fromBased (C : Realization (Y).variation A) : Realization S.variation A where
  C i t := C.C i t * (S.variation.referenceTransport z i).l
  det i := by
    rw [det_mul]
    exact mul_ne_zero (C.det i) (S.variation.referenceTransport z i).det_left_ne_zero
  equation i := by
    simpa only [mul_assoc] using (C.equation i).mul_const (S.variation.referenceTransport z i).l
  overlap i := by
    have hi := (Y).variation.openPatch i i ((Y).variation.covers i)
    refine ((C.overlap i).and hi).mono fun j ⟨h, hj⟩ _ => ?_
    have he := h hj
    rw [basedEnd_change (B := LineProduct.base P) S z (V.mem_connectedPatch j) hj] at he
    rw [← he]
    simp only [mul_assoc, (S.variation.referenceTransport z i).vl, mul_one]

private theorem fromBased_center (C : Realization (Y).variation A) :
    (fromBased S z C).C z (coord z) = C.C z (coord z) := by
  change C.C z _ * (S.variation.referenceTransport z z).l = C.C z _
  rw [Variation.referenceTransport_self, RationalChange.one_l, mul_one]

private theorem fromBased_filtration (C : Realization (Y).variation A) (i : Space P) (q : ℤ) :
    (fromBased S z C).filtration i q = C.filtration i q := by
  rw [Realization.filtration_step, Realization.filtration_step]
  change step S.label ((C.C i _ * (S.variation.referenceTransport z i).l)* S.variation.H i i) q =
    step S.label (C.C i _ * (S.variation.based (smooth P) z).H i i) q
  rw [S.variation.based_H, mul_assoc]

end

variable {B : ModelObj} {V : Variation B.M r} {z : B.X} {f : Space P → B.X}

theorem pullSplit_connection (hf : (model P).RegularInCharts B.M f)
    (D : V.MonodromySplit B.smooth z) (c : Space P)
    (hg : ((V.based B.smooth z).pullback hf).genericGroup c = (V.based B.smooth z).genericGroup (f c))
    (hm : lieSpace (((V.based B.smooth z).pullback hf).rational_algebraicMonodromy c) =
      lieSpace ((V.based B.smooth z).rational_algebraicMonodromy (f c))) :
    ArithmeticConnection (pullSplit (A := LineProduct.base P) hf D c hg hm).moving.variation ↔
      ArithmeticConnection (D.moving.variation.pullback hf) := by
  let S := pullEnd (A := LineProduct.base P) D.moving hf
  constructor
  · rintro ⟨A, hA, hL, ⟨C⟩⟩
    exact ⟨A, hA, hL, ⟨fromBased S c C⟩⟩
  rintro ⟨A, hA, hL, ⟨C⟩⟩
  exact ⟨A, hA, hL, ⟨toBased S c C⟩⟩

private theorem intertwines_frame (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hz : 0 ∉ P)
    {U : FilteredLine.Data s} (ha : Defined P U) {H : Mat s} (hH : H.det ≠ 0)
    (he : ∀ u v, H.mulVec (E.br ℂ u v) = bracket U 0 (H.mulVec u) (H.mulVec v))
    (σ : ArithmeticAut) : Intertwines σ (E.adjointMap ℂ) (E.adjointMap ℂ) (H⁻¹ * ((H⁻¹).map σ)⁻¹) := by
  have hact i : act U σ i (σ 0) = U i 0 := by
    rw [act, conjugate_apply, ← (ha i).equivariant hp σ _ hz, map_zero]
  have hb (u v : Vec s) : bracket U 0 (σ ∘ u) (σ ∘ v) = σ ∘ bracket U 0 u v := by
    simpa only [bracket, hact] using bracket_acted (A := U) σ 0 u v
  have hi := isUnit_iff_ne_zero.mpr hH
  have hmap : ((H⁻¹).map σ)⁻¹ = H.map σ := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul_mat, nonsing_inv_mul _ hi]
    exact map_one σ.toRingHom.mapMatrix
  let M := H⁻¹ * ((H⁻¹).map σ)⁻¹
  have hv (w : Vec s) : H.mulVec (M.mulVec (σ ∘ w)) = σ ∘ H.mulVec w := by
    rw [mulVec_mulVec, show H * M = H.map σ from (mul_nonsing_inv_cancel_left _ _ hi).trans hmap]
    exact funext fun i => (σ.toRingHom.map_mulVec H w i).symm
  change Intertwines σ _ _ M
  intro u v
  rw [E.adjoint_mulVec, E.adjoint_mulVec]
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det H).mpr hi)
  rw [hv, he, he, hv, hv, hb]

open AffinePrincipal
variable {d N : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {W : Variation (obj p hp).M r} {y : (obj p hp).X}
    (D : W.MonodromySplit (obj p hp).smooth y) (x : (obj p hp).X)
local notation "W₀" => W.based (ModelObj.smooth (obj p hp)) y
local notation "W₁" => Variation.pullback W₀ (regular_arcMap x N)
local notation "O" => AffineLine.of 0 (zero_notMem_punctures x N)

/-- The split center and the arc center can differ. The hypothesis
on the unfiltered connection is imposed in the original markings. -/
theorem moving_arc_of_retained
    (hg : (W₁).genericGroup O = (W₀).genericGroup x)
    (hm : lieSpace ((W₁).rational_algebraicMonodromy O) = lieSpace ((W₀).rational_algebraicMonodromy x))
    (ht : Determines D.moving.variation.label p.totalDegree N)
    (hP : ∀ t ∈ punctures x N, IsAlgebraic ℚ t)
    (h : ArithmeticConnection (D.moving.variation.pullback (regular_arcMap x N))) :
    ∃ C F, Normalized D.moving.variation x C F ∧
      (∀ v : Vec d, (∀ i, IsAlgebraic ℚ (v i)) → ∀ i j k, IsAlgebraic ℚ (rayJet F v i j k)) ∧
      ∀ σ, Intertwines σ (D.E.adjointMap ℂ) (D.E.adjointMap ℂ) (C * (C.map σ)⁻¹) := by
  let P := punctures x N
  let o := O
  have he : arcMap x N o = x := arcMap_zero x N _
  have hg' : (W₁).genericGroup o = (W₀).genericGroup (arcMap x N o) := by rw [he]; exact hg
  have hm' : lieSpace ((W₁).rational_algebraicMonodromy o) =
      lieSpace ((W₀).rational_algebraicMonodromy (arcMap x N o)) := by rw [he]; exact hm
  let S := pullEnd (A := LineProduct.base P) (B := obj p hp) D.moving (regular_arcMap x N)
  let T := pullSplit (A := LineProduct.base P) (B := obj p hp) (regular_arcMap x N) D o hg' hm'
  have hT : ArithmeticConnection T.moving.variation :=
    (pullSplit_connection (B := obj p hp) (regular_arcMap x N) D o hg' hm').mpr h
  obtain ⟨U, ⟨_, _, Z, hZ, hbr⟩, hU⟩ := (arithmetic_iff_connection T hP).mpr hT
  let Y : Realization (D.moving.variation.pullback (regular_arcMap x N)) (U none) := fromBased S o Z
  have hY i q : Y.filtration i q = step D.moving.variation.label 1 q :=
    (fromBased_filtration S o Z i q).trans (hZ i q)
  obtain ⟨F, hF, hj⟩ := algebraic_ray_jets D.moving.variation x ht hP Y (hU none) hY
  refine ⟨_, F, hF, hj, fun σ => ?_⟩
  have h₀ : Y.C o 0 = Z.C o (coord o) := fromBased_center S o Z
  apply intertwines_frame (E := D.E) hP (zero_notMem_punctures x N) hU (Y.det o) _ σ
  change ∀ u v, (Y.C o 0).mulVec (D.E.br ℂ u v) = bracket U 0 ((Y.C o 0).mulVec u) ((Y.C o 0).mulVec v)
  rw [h₀]
  intro u v
  exact ((Z.bracket_frame _ o u v).symm).trans (hbr o _ _)

end
end ZilberPink.Coordinates.FlagJets.Recenter
