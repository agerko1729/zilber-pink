import ZilberPink.AVAdjoint

/-!
# The sublattice in the original endomorphism markings

Undoing the reference transport gives saturated integral embeddings
on the shrunk patches. These are compatible on overlaps as maps
of integral local systems and respect the weight-zero splittings.
-/

namespace ZilberPink.Coordinates

open EndHodge

variable {r s : ℕ}

theorem IntegralEmbedding.exists_end_change (E : IntegralEmbedding (r*r) s)
    (e : RationalChange r) (he : e.integral) :
    ∃ F : IntegralEmbedding (r*r) s, F.A = action e.v * E.A := by
  choose u hu using he.1
  choose v hv using he.2
  let U : Matrix (Fin r) (Fin r) ℤ := u
  let W : Matrix (Fin r) (Fin r) ℤ := v
  have hU : U.map (Int.castRingHom ℂ) = e.l := Matrix.ext hu
  have hW : W.map (Int.castRingHom ℂ) = e.v := Matrix.ext hv
  have h : U * W = 1 := by
    have h' : (U * W).map (Int.castRingHom ℂ) = (1 : Matrix (Fin r) (Fin r) ℤ).map (Int.castRingHom ℂ) := by
      rw [Matrix.map_mul, hU, hW, e.lv]
      simp
    exact Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h' i) j)
  let F : IntegralEmbedding (r*r) s := {
    entry := pair W U * E.entry
    retract := E.retract * pair U W
    left_inv := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pair U W), pair_mul, h, pair_one,
      Matrix.one_mul, E.left_inv] }
  refine ⟨F, ?_⟩
  change (pair W U * E.entry).map (Int.castRingHom ℂ) = _
  rw [Matrix.map_mul, pair_map, hU, hW, action, Matrix.inv_eq_right_inv e.vl]
  rfl

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)
    {E : IntegralEmbedding (r*r) s} (D : (V.based hs z).endomorphisms.Subsystem E)

theorem endSubsystem_original :
    ∃ F : X → IntegralEmbedding (r*r) s, (∀ i, (F i).A = action (V.referenceTransport z i).v * E.A) ∧
      (∀ i x, x ∈ V.connectedPatch i →
        (F i).Compatible V.endomorphisms.label (V.endomorphisms.H i x) D.label (D.H i x)) ∧
      ∀ i j x, x ∈ V.connectedPatch i → x ∈ V.connectedPatch j →
        (F i).entry * D.variation.change i j x = V.endomorphisms.change i j x * (F j).entry := by
  let T := V.referenceTransport z
  let W := V.based hs z
  have hi (i : X) : (T i).integral := by
    obtain ⟨γ,hγ⟩ := V.exists_referenceTransport z i
    rw [show T i = V.transportChange γ from hγ.symm]
    exact V.transportChange_integral γ
  choose F he using fun i => E.exists_end_change (T i) (hi i)
  refine ⟨F, he, ?_, ?_⟩
  · intro i x hx t ht
    have hh := D.compatible i x hx t ht
    have hB : W.endomorphisms.H i x = action (T i).l * V.endomorphisms.H i x := by
      change action ((V.based hs z).H i x) = _
      rw [V.based_H, action_mul]
      rfl
    have hl : (action (T i).l)⁻¹ = action (T i).v := by
      apply Matrix.inv_eq_right_inv
      rw [← action_mul, (T i).lv, action_one]
    have hT : torusOperator 0 W.endomorphisms.label (W.endomorphisms.H i x) t =
        action (T i).l * torusOperator 0 V.endomorphisms.label (V.endomorphisms.H i x) t * action (T i).v := by
      rw [hB, show W.endomorphisms.label = V.endomorphisms.label from rfl]
      simp only [torusOperator, Matrix.mul_inv_rev, hl, mul_assoc]
    rw [he, Matrix.mul_assoc, hh, hT]
    simp only [← Matrix.mul_assoc, ← action_mul, (T i).vl, action_one, Matrix.one_mul]
  · intro i j x hx hy
    let e := V.transition (V.connectedPatch_subset i hx) (V.connectedPatch_subset j hy)
    let f := W.transition hx hy
    have hT : f.l = (T i).l * e.l * (T j).v := by
      have h := (V.originalLattice z).transition_eq hs hx hy
      change f = (1 * T i) * e * (1 * T j)⁻¹ at h
      rw [h, one_mul, one_mul, RationalChange.mul_l, RationalChange.mul_l, RationalChange.inv_l]
    have hw : E.A * (D.variation.change i j x).map (Int.castRingHom ℂ) = action f.l * E.A := by
      rw [← W.endomorphism_change hx hy]
      exact D.intertwine_change hx hy
    have h : ((F i).entry * D.variation.change i j x).map (Int.castRingHom ℂ) =
        (V.endomorphisms.change i j x * (F j).entry).map (Int.castRingHom ℂ) := by
      rw [Matrix.map_mul, Matrix.map_mul]
      change (F i).A * _ = (pair (V.change i j x) (V.change j i x)).map _ * (F j).A
      rw [V.endomorphism_change (V.connectedPatch_subset _ hx) (V.connectedPatch_subset _ hy),
        he, he, Matrix.mul_assoc, hw, hT]
      simp only [← Matrix.mul_assoc, ← action_mul, (T i).vl, one_mul]
      rfl
    exact Matrix.ext fun k l => Int.cast_injective (congrFun (congrFun h k) l)

theorem endSubsystem_subobject : V.endomorphisms.LocalHodgeSubobject D.variation := by
  obtain ⟨F,_,hc,_⟩ := V.endSubsystem_original hs z D
  refine ⟨rfl, fun x => ⟨x,x,(F x).A,(F x).rational_A,(F x).injective,?_⟩⟩
  exact (V.open_connectedPatch hs x x (V.mem_connectedPatch x)).mono fun y hy =>
    ⟨V.connectedPatch_subset x hy, hy, hc x y hy⟩

end Variation
end ZilberPink.Coordinates
