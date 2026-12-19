import ZilberPink.ASSeed

/-!
# Commutativity of the endomorphism algebra on the square

An intertwiner acts on the two-sided span both by left and
by right multiplication by its value at the identity.
-/

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set HodgeSum EndHodge

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)

theorem transport_left (γ : Path (M.point z) (M.point z)) {T : Mat r} (ht : T ∈ V.loopSpan z) :
    (D.sub.variation.transportChange ((M.regular_mk_right M z).onPath γ.symm)).l.mulVec (D.encode T) =
      D.encode (T * (V.transportChange γ).l) := by
  have hi : (V.transportChange γ.symm).l⁻¹ = (V.transportChange γ).l := by
    rw [transportChange_symm_l, Matrix.inv_eq_right_inv (V.transportChange γ).vl]
  have h : (1 : Mat r) * T * (V.transportChange γ.symm).l⁻¹ ∈ V.loopSpan z := by
    rw [hi, one_mul]
    exact V.loopSpan_mul z ht (V.loop_mem_span z γ)
  simpa only [hi, one_mul] using D.transport_encode (V.transportChange γ.symm).det_left_ne_zero (by simp)
    ht h _ (V.squarePair_left z γ.symm)

def Intertwines (A : Mat D.s) : Prop :=
  ∀ γ : Path ((M.segre M).point ⟨z, z⟩) ((M.segre M).point ⟨z, z⟩), Commute A (D.sub.variation.transportChange γ).l

private theorem intertwines_both {A : Mat D.s} (ha : D.Intertwines A) {T : Mat r} (ht : T ∈ V.loopSpan z)
    (he : A.mulVec D.seed = D.encode T) {U : Mat r} (hu : U ∈ V.loopSpan z) :
    A.mulVec (D.encode U) = D.encode (U * T) ∧ A.mulVec (D.encode U) = D.encode (T * U) := by
  have hc (γ : Path ((M.segre M).point ⟨z, z⟩) ((M.segre M).point ⟨z, z⟩)) :
      A.mulVec ((D.sub.variation.transportChange γ).l.mulVec D.seed) =
        (D.sub.variation.transportChange γ).l.mulVec (D.encode T) := by
    rw [Matrix.mulVec_mulVec, (ha γ).eq, ← Matrix.mulVec_mulVec, he]
  induction hu using Submodule.span_induction with
  | mem U hu =>
    obtain ⟨_, ⟨γ, rfl⟩, rfl⟩ := hu
    constructor
    · simpa only [D.transport_seed, D.transport_right γ ht] using hc ((M.regular_mk_left M z).onPath γ)
    simpa only [seed, D.transport_left γ (V.loopSpan_one z), D.transport_left γ ht, one_mul]
      using hc ((M.regular_mk_right M z).onPath γ.symm)
  | zero => simp
  | add U W _ _ hu hw =>
    constructor
    · simp only [map_add, Matrix.mulVec_add, add_mul, hu.1, hw.1]
    simp only [map_add, Matrix.mulVec_add, mul_add, hu.2, hw.2]
  | smul c U _ hu =>
    constructor
    · simp only [map_smul, Matrix.mulVec_smul, smul_mul_assoc, hu.1]
    simp only [map_smul, Matrix.mulVec_smul, mul_smul_comm, hu.2]

theorem commute (A B : Mat D.s) (ha : D.Intertwines A) (hb : D.Intertwines B) : Commute A B := by
  obtain ⟨T, ht, he⟩ := D.encode_surj (A.mulVec D.seed)
  obtain ⟨U, hu, hf⟩ := D.encode_surj (B.mulVec D.seed)
  have ha' (Y : Mat r) (hy : Y ∈ V.loopSpan z) := (D.intertwines_both ha ht he.symm hy).1
  have hb' (Y : Mat r) (hy : Y ∈ V.loopSpan z) := (D.intertwines_both hb hu hf.symm hy).2
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  obtain ⟨Y, hy, rfl⟩ := D.encode_surj v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hb' _ hy, ha' _ hy,
    ha' _ (V.loopSpan_mul z hu hy), hb' _ (V.loopSpan_mul z hy ht), mul_assoc]

end ZilberPink.Coordinates.Variation.SquareSpan
