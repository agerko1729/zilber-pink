import ZilberPink.AVHorizontal
import ZilberPink.AVFrame
import ZilberPink.HCSubobject
import ZilberPink.MarkedImage

/-!
# Integral subvariations in flat markings

The saturated sublattice is represented in each marking by the
same inclusion matrix. The splitting in its coordinates can be
chosen independently at each point. The inclusion must respect
the splitting, and transitions must preserve the subspace.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}

structure Subsystem (V : Variation M r) (E : IntegralEmbedding r s) where
  weight : V.weight = 0
  label : Fin s → ℤ
  H : X → X → Mat s
  basis : ∀ i x, x ∈ V.patch i → (H i x).det ≠ 0
  compatible : ∀ i x, x ∈ V.patch i → E.Compatible V.label (V.H i x) label (H i x)
  invariant : ∀ i j x (hi : x ∈ V.patch i) (hj : x ∈ V.patch j),
    MapsTo (V.transition hi hj).l.mulVec E.space E.space

namespace Subsystem

variable {V : Variation M r} {E : IntegralEmbedding r s} (D : V.Subsystem E) {i j k x : X}

theorem polarized (hi : x ∈ V.patch i) : Polarized 0 D.label (E.form (V.Q i)) (D.H i x) :=
  E.polarized (D.weight ▸ V.polarized _ _ hi) (D.basis _ _ hi) (D.compatible _ _ hi)

theorem projection (i : X) :
    ∃ P : MTQuotient r s, P.sectionMap = E.A ∧ ∀ x ∈ V.patch i,
      P.Compatible 0 V.label (V.H i x) D.label (D.H i x) := by
  have hi := V.covers i
  obtain ⟨P, hs, hp⟩ := E.exists_projection (D.weight ▸ V.polarized _ _ hi)
    (D.basis _ _ hi) (D.compatible _ _ hi)
  exact ⟨P, hs, fun x hx => MTQuotient.compatible_of_adjoint (D.weight ▸ V.polarized _ _ hx)
    (D.polarized hx) (D.compatible i x hx) hp⟩

def change (_ : V.Subsystem E) (i j x : X) : Matrix (Fin s) (Fin s) ℤ :=
  E.retract * V.change i j x * E.entry

theorem change_map (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    (D.change i j x).map (Int.castRingHom ℂ) = E.L * (V.transition hi hj).l * E.A := by
  rw [change, Matrix.map_mul, Matrix.map_mul]
  rfl

theorem intertwine_change (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    E.A * (D.change i j x).map (Int.castRingHom ℂ) = (V.transition hi hj).l * E.A := by
  rw [D.change_map hi hj, E.induce (D.invariant _ _ _ hi hj)]

theorem intertwine_integral (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    E.entry * D.change i j x = V.change i j x * E.entry := by
  have he := D.intertwine_change hi hj
  change E.entry.map (Int.castRingHom ℂ) * _ = (V.change i j x).map (Int.castRingHom ℂ) * E.entry.map _ at he
  rw [← Matrix.map_mul, ← Matrix.map_mul] at he
  exact Matrix.ext fun k l => Int.cast_injective (congrFun (congrFun he k) l)

theorem change_piece (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) (p : ℤ) :
    ((D.change i j x).map (Int.castRingHom ℂ)).mulVec '' piece D.label (D.H j x) p =
      piece D.label (D.H i x) p := by
  let T := (D.change i j x).map (Int.castRingHom ℂ)
  have hd : T.det ≠ 0 := by
    rw [show T = _ from D.change_map hi hj]
    exact E.induced_det_ne (V.transition hi hj).det_left_ne_zero (D.invariant _ _ _ hi hj)
  have hc (k : X) (hk : x ∈ V.patch k) (v : Vec s) :
      E.A.mulVec v ∈ piece V.label (V.H k x) p ↔ v ∈ piece D.label (D.H k x) p :=
    WeightZeroMap.piece_iff (D.compatible _ _ hk) (D.basis _ _ hk) (V.polarized _ _ hk).basis E.injective _ _
  have hh := (Matrix.isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hd)
  let e := V.transition hi hj
  have he : Function.Injective e.l.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr e.det_left_ne_zero))
  change T.mulVec '' _ = _
  ext v
  obtain ⟨u,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hh v
  rw [(Matrix.mulVec_injective_of_isUnit hh).mem_set_image, ← hc i hi, ← hc j hj, Matrix.mulVec_mulVec,
    show E.A * T = e.l * E.A from D.intertwine_change hi hj, ← Matrix.mulVec_mulVec,
    ← show e.l.mulVec '' piece V.label (V.H j x) p = piece V.label (V.H i x) p from
      V.compatibility _ _ _ hi hj p, he.mem_set_image]

theorem transversality (i : X) (d : ℕ) (f : Vec d → X) (hf : M.Plot f)
    (hi : ∀ᶠ t in 𝓝 0, f t ∈ V.patch i) : ∃ B, HorizontalFrame D.label (D.H i ∘ f) B := by
  obtain ⟨F,hF⟩ := V.transversality i d f hf hi
  obtain ⟨P,hs,hP⟩ := D.projection i
  apply hF.exists_of_summand P.q E.A (hs ▸ P.right_inv)
  · have h := hi.self_of_nhds
    exact WeightZeroMap.maps_step (D.compatible _ _ h) (D.basis _ _ h) (V.polarized _ _ h).basis
  · exact hi.mono fun t h => ⟨D.basis _ _ h, WeightZeroMap.maps_step (hP _ h)
      (V.polarized _ _ h).basis (D.basis _ _ h)⟩

noncomputable def variation : Variation M s where
  weight := 0
  label := D.label
  patch := V.patch
  covers := V.covers
  openPatch := V.openPatch
  change := D.change
  id_change i x hi := by rw [change, V.id_change i x hi, Matrix.mul_one, E.left_inv]
  cocycle i j k x hi hj hk := by
    change E.retract * V.change i j x * E.entry * D.change j k x = _
    rw [Matrix.mul_assoc, D.intertwine_integral hj hk, ← Matrix.mul_assoc,
      Matrix.mul_assoc E.retract, V.cocycle _ _ _ _ hi hj hk]
    rfl
  locallyConstant i j x hi hj :=
    (V.locallyConstant i j x hi hj).mono fun _ h => congrArg (fun T => E.retract * T * E.entry) h
  Q i := E.form (V.Q i)
  H := D.H
  polarized _ _ hi := D.polarized hi
  isometry i j x hi hj v u := by
    dsimp only
    simp only [E.pairing_form, Matrix.mulVec_mulVec, D.intertwine_change hi hj]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact V.isometry _ _ _ hi hj _ _
  compatibility _ _ _ hi hj := D.change_piece hi hj
  transversality := D.transversality

theorem subobject : V.LocalHodgeSubobject D.variation := by
  refine ⟨D.weight, fun x => ⟨x,x,E.A,E.rational_A,E.injective,(V.openPatch x x (V.covers x)).mono ?_⟩⟩
  intro y hy
  refine ⟨hy,hy,?_⟩
  rw [D.weight]
  exact D.compatible x y hy

theorem quotient : V.LocalHodgeQuotient D.variation := D.subobject.quotient

end Subsystem
end ZilberPink.Coordinates.Variation
