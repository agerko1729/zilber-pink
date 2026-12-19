import ZilberPink.MMMonodromy
import ZilberPink.MKAdjoint

/-!
# Recovering a moving variation from its moving adjoint

The bracket gives rational bijections in the flat markings.
The change to the second reference marking is included
explicitly. The maps respect parallel transport and all
Hodge torus operators on the smaller patches.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (B : D.moving.variation.MonodromySplit hs z)

noncomputable def movingBracket (i : X) : Matrix (Fin B.s) (Fin D.s) ℂ :=
  B.E.L * D.E.bracketMatrix * (D.moving.variation.referenceTransport z i).l

theorem movingBracket_rational (i : X) (σ : ℂ ≃+* ℂ) :
    (D.movingBracket B i).map σ = D.movingBracket B i := by
  let e := D.moving.variation.referenceTransport z i
  have he : e.l.map σ = e.l := (MTQuotient.ofChange e).rational_q σ
  have hl : B.E.L.map σ = B.E.L := B.E.coordinates.rational_q σ
  change (B.E.L * D.E.bracketMatrix * e.l).map σ = _
  rw [Matrix.map_mul, Matrix.map_mul, hl, D.E.rational_bracketMatrix, he]
  rfl

theorem movingBracket_eq (i : X) :
    B.E.A * D.movingBracket B i = D.E.bracketMatrix * (D.moving.variation.referenceTransport z i).l := by
  have he : B.E.A * (B.E.L * D.E.bracketMatrix) = D.E.bracketMatrix := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    apply B.E.project
    rw [B.monodromy, ← D.bracketMatrix_range]
    exact ⟨v, rfl⟩
  rw [movingBracket, ← Matrix.mul_assoc, he]

theorem movingBracket_bijective (i : X) : Function.Bijective (D.movingBracket B i).mulVec := by
  let e := D.moving.variation.referenceTransport z i
  have he (v : Vec D.s) : B.E.A.mulVec ((D.movingBracket B i).mulVec v) =
      D.E.bracketMatrix.mulVec (e.l.mulVec v) := by
    rw [Matrix.mulVec_mulVec, D.movingBracket_eq, ← Matrix.mulVec_mulVec]
  constructor
  · intro v w h
    have hh := D.bracketMatrix_injective ((he v).symm.trans ((congrArg B.E.A.mulVec h).trans (he w)))
    simpa only [Matrix.mulVec_mulVec, e.vl, Matrix.one_mulVec] using congrArg e.v.mulVec hh
  intro v
  have hv : B.E.A.mulVec v ∈ D.E.bracketMatrix.mulVecLin.range := by
    rw [D.bracketMatrix_range, ← B.monodromy]
    exact B.E.mem_space v
  obtain ⟨u, hu⟩ := hv
  refine ⟨e.v.mulVec u, B.E.injective ?_⟩
  rw [he, Matrix.mulVec_mulVec u, e.lv, Matrix.one_mulVec]
  exact hu

private theorem movingBracket_intertwine {i j : X} {T U : Mat D.s} {S : Mat B.s}
    (ht : D.E.bracketMatrix * T = action T * D.E.bracketMatrix)
    (hu : (D.moving.variation.referenceTransport z j).l * T = U * (D.moving.variation.referenceTransport z i).l)
    (hb : B.E.A * S = action U * B.E.A) : D.movingBracket B j * T = S * D.movingBracket B i := by
  let e := D.moving.variation.referenceTransport z
  have he (k : X) : B.E.A * D.movingBracket B k = action (e k).l * D.E.bracketMatrix := by
    rw [D.movingBracket_eq]
    obtain ⟨γ, hγ⟩ := D.moving.variation.exists_referenceTransport z k
    simpa only [hγ] using D.bracketMatrix_transport γ
  have hh : B.E.A * (D.movingBracket B j * T) = B.E.A * (S * D.movingBracket B i) := by
    rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, ht, ← Matrix.mul_assoc, ← action_mul,
      show (e j).l * T = U * (e i).l from hu, action_mul, Matrix.mul_assoc, ← he, ← Matrix.mul_assoc,
      ← hb, Matrix.mul_assoc]
  simpa only [← Matrix.mul_assoc, B.E.LA, Matrix.one_mul] using congrArg (fun A => B.E.L * A) hh

theorem movingBracket_transport {x y : X} (γ : Path (M.point x) (M.point y)) :
    D.movingBracket B y * (D.moving.variation.transportChange γ).l =
      (B.moving.variation.transportChange γ).l * D.movingBracket B x := by
  let W := D.moving.variation
  let e := W.referenceTransport z
  have hu : (W.based hs z).transportChange γ = e y * W.transportChange γ * (e x)⁻¹ := by
    have h := (W.originalLattice z).transportChange hs γ
    change _ = (1 * e y) * W.transportChange γ * (1 * e x)⁻¹ at h
    rwa [one_mul, one_mul] at h
  apply D.movingBracket_intertwine B (U := ((W.based hs z).transportChange γ).l) (D.bracketMatrix_transport γ)
  · change (e y).l * _ = _ * (e x).l
    rw [hu, RationalChange.mul_l, RationalChange.mul_l, RationalChange.inv_l, mul_assoc, (e x).vl, mul_one]
  rw [← (W.based hs z).end_transport]
  exact B.moving.intertwine_transport γ

theorem movingBracket_torus {i x : X} (hi : x ∈ B.moving.variation.patch i) {t : ℂ} (ht : t ≠ 0) :
    D.movingBracket B i * torusOperator 0 D.moving.label (D.moving.H i x) t =
      torusOperator 0 B.moving.label (B.moving.H i x) t * D.movingBracket B i := by
  let W := D.moving.variation
  let U := torusOperator 0 W.label ((W.based hs z).H i x) t
  have hw : x ∈ W.patch i := W.connectedPatch_subset i hi
  apply D.movingBracket_intertwine B (U := U) (D.bracketMatrix_torus hw ht)
  · let e := W.referenceTransport z i
    change e.l * torusOperator 0 W.label (W.H i x) t = U * e.l
    unfold U
    rw [W.based_H]
    change _ = torusOperator 0 W.label (e.l * W.H i x) t * e.l
    simp only [torusOperator, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv e.lv, mul_assoc, e.vl, mul_one]
  change _ = action (torusOperator 0 W.label ((W.based hs z).H i x) t) * B.E.A
  rw [action_torusOperator _ _ ((W.based hs z).polarized i x hi).basis ht]
  exact B.moving.compatible i x hi t ht

theorem moving_subobject : B.moving.variation.LocalHodgeSubobject D.moving.variation := by
  refine ⟨rfl, fun i => ⟨i, i, D.movingBracket B i, D.movingBracket_rational B i,
    (D.movingBracket_bijective B i).1, ?_⟩⟩
  refine (B.moving.variation.openPatch i i (B.moving.variation.covers i)).mono ?_
  exact fun x hx => ⟨hx, D.moving.variation.connectedPatch_subset i hx, fun _ h => D.movingBracket_torus B hx h⟩

theorem moving_representation : B.moving.variation.LocalHodgeRepresentation D.moving.variation :=
  (D.moving_subobject B).quotient.representation

theorem moving_orbit_eq (Z : Subvariety X) : B.moving.variation.data.a Z = D.moving.variation.data.a Z :=
  le_antisymm ((D.moving.variation.endSubsystem_representation hs z B.moving).orbit_le Z)
    ((D.moving_representation B).orbit_le Z)

end ZilberPink.Coordinates.Variation.MonodromySplit
