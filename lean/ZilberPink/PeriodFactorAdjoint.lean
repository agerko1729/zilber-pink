import ZilberPink.PeriodFactorPaths
import ZilberPink.MATransport
import ZilberPink.YRRational

/-!
# The loop ambiguity acts trivially in the generic Lie algebra

Flag-preserving transports act on the endomorphism variation
and its subsystems. At a maximal point, a flag stabilizer
commutes with the whole generic group and its Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x y : X} {γ : Path (M.point x) (M.point y)}

theorem FlagPath.torus (h : V.FlagPath γ) (t : ℂ) :
    (V.transportChange γ).l * torusOperator V.weight V.label (V.H x x) t =
      torusOperator V.weight V.label (V.H y y) t * (V.transportChange γ).l := by
  have he : (V.transportChange γ).l.map (starRingEnd ℂ) = (V.transportChange γ).l := by
    ext i j
    obtain ⟨q,hq⟩ := (V.transportChange γ).l_rat i j
    simp [← hq]
  exact (intertwine_torusOperator (V.polarized _ _ (V.covers x)) (V.polarized _ _ (V.covers y)) he h t).symm

theorem FlagPath.of_torus (h : ∀ t : ℂ, t ≠ 0 → (V.transportChange γ).l * torusOperator V.weight V.label (V.H x x) t =
    torusOperator V.weight V.label (V.H y y) t * (V.transportChange γ).l) : V.FlagPath γ :=
  (WeightZeroMap.of_common_weight (V.polarized _ _ (V.covers x)).basis (V.polarized _ _ (V.covers y)).basis h).step_image
    (V.transportChange γ).det_left_ne_zero (V.polarized _ _ (V.covers x)).basis (V.polarized _ _ (V.covers y)).basis

theorem FlagPath.endomorphisms (h : V.FlagPath γ) : V.endomorphisms.FlagPath γ := by
  apply FlagPath.of_torus
  intro t ht
  rw [V.end_transport,V.endomorphisms_torusOperator (V.covers x) ht,V.endomorphisms_torusOperator (V.covers y) ht,
    ← action_mul,← action_mul,h.torus]

theorem FlagPath.subsystem (h : V.FlagPath γ) {E : IntegralEmbedding r s} (D : V.Subsystem E) :
    D.variation.FlagPath γ := by
  apply FlagPath.of_torus
  intro t ht
  have he := h.torus t
  rw [D.weight] at he
  have hh (a : X) : E.A * torusOperator D.variation.weight D.variation.label (D.variation.H a a) t =
      torusOperator 0 V.label (V.H a a) t * E.A := D.compatible a a (V.covers a) t ht
  have hi := D.intertwine_transport γ
  have hk : Function.Injective (fun T : Mat s => E.A * T) := by
    intro u v hu
    simpa only [← Matrix.mul_assoc,E.LA,Matrix.one_mul] using congrArg (E.L * ·) hu
  apply hk
  dsimp only
  rw [← Matrix.mul_assoc,hi,Matrix.mul_assoc,hh x,← Matrix.mul_assoc,he,Matrix.mul_assoc,
    ← hi,← Matrix.mul_assoc,← hh y,Matrix.mul_assoc]

variable [IrreducibleSpace X] (hs : M.Smooth) (z : X)

theorem FlagPath.based (h : V.FlagPath γ) : (V.based hs z).FlagPath γ := by
  intro p
  let D := V.originalLattice z
  change ((D.variation hs).transportChange γ).l.mulVec '' step V.label ((D.marking x).l * V.H x x) p =
    step V.label ((D.marking y).l * V.H y y) p
  rw [D.transportChange hs,show step V.label ((D.marking x).l * V.H x x) p = _ from columnSpace_mul ..,
    ← RationalChange.comp_image]
  change (D.marking y * V.transportChange γ * (D.marking x)⁻¹ * D.marking x).l.mulVec '' step V.label (V.H x x) p = _
  rw [inv_mul_cancel_right]
  change ((D.marking y).comp _).l.mulVec '' _ = _
  rw [RationalChange.comp_image,h p]
  exact (columnSpace_mul ..).symm

theorem based_markedGroup_eq_of_max (hm : V.dimPointLie x = V.data.g (whole X)) :
    (V.based hs z).markedGroup x x = V.genericGroup z := by
  obtain ⟨δ,he⟩ := V.exists_referenceTransport z x
  rw [V.genericGroup_eq_transport hs hm δ]
  change pointGroup V.weight V.label ((V.based hs z).H x x) = _
  rw [V.based_H,← he]
  exact ((V.transportChange δ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)).symm

theorem FlagPath.adjoint_loop {δ : Path (M.point x) (M.point x)} (h : V.FlagPath δ)
    (hm : V.dimPointLie x = V.data.g (whole X)) {E : IntegralEmbedding (r*r) s}
    (D : (V.based hs z).endomorphisms.Subsystem E) (hE : E.space ≤ lieSubspace (V.rational_genericGroup hs z)) :
    D.variation.transportChange δ = 1 := by
  let W := V.based hs z
  let e := W.transportChange δ
  have hp : e.l ∈ parabolic W.label (W.H x x) := by
    intro p v hv
    rw [← h.based hs z p]
    exact mem_image_of_mem _ hv
  have hc (T : Mat r) (ht : T ∈ V.genericGroup z) : Commute T e.l := by
    rw [← based_markedGroup_eq_of_max hs z hm] at ht
    exact e.commute_pointGroup_of_parabolic (W.polarized x x (W.covers x)) hp ht
  apply RationalChange.eq_of_left_eq
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [RationalChange.one_l,Matrix.one_mulVec]
  apply E.injective
  apply (unpackEquiv r).injective
  change unpack (E.A.mulVec ((D.variation.transportChange δ).l.mulVec v)) = unpack (E.A.mulVec v)
  rw [D.end_transport δ v]
  apply (e.act_eq_self_iff_commute _).mpr
  exact Arithmetic.commutes_on_span e.l hc
    (lie_subset_submodule (Submodule.subset_span (R := ℂ)) (hE (E.mem_space v)))

end ZilberPink.Coordinates.Variation
