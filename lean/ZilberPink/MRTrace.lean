import ZilberPink.MRSpan
import ZilberPink.MLSmooth
import ZilberPink.TSSubquotient

/-!
# Constructing a linear map between loop representations

Equality of the characters makes the projection of the
joint span to the first matrix space injective, by trace
separation on the second span. Subquotients and arbitrary
complex injections or surjections give further constructions.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s) (z : X)

theorem exists_loopMap_of_trace [IrreducibleSpace X] (hs : M.Smooth)
    (h : ∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l.trace = (W.transportChange γ).l.trace) :
    ∃ F : Mat r →ₗ[ℂ] Mat s, V.LoopMap W z F := by
  let t := fun γ : Path (M.point z) (M.point z) => ((V.transportChange γ).l, (W.transportChange γ).l)
  let U := Submodule.span ℂ (range t)
  let P := (LinearMap.fst ℂ (Mat r) (Mat s)).comp U.subtype
  let Q := (LinearMap.snd ℂ (Mat r) (Mat s)).comp U.subtype
  have htr (u : Mat r × Mat s) (hu : u ∈ U) (γ : Path (M.point z) (M.point z)) :
      (u.1 * (V.transportChange γ).l).trace = (u.2 * (W.transportChange γ).l).trace := by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ, rfl⟩ := hx
      simpa only [transportChange_trans_mul, RationalChange.mul_l] using h (γ.trans δ)
    | zero => simp
    | add _ _ _ _ ha hb => simp only [Prod.fst_add, Prod.snd_add, add_mul, Matrix.trace_add, ha, hb]
    | smul _ _ _ ha => simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, Matrix.trace_smul, ha]
  have hq : U ≤ (W.loopSpan z).comap (LinearMap.snd ℂ (Mat r) (Mat s)) :=
    Submodule.span_le.mpr (by rintro _ ⟨γ, rfl⟩; exact W.loop_mem_span z γ)
  have hi : P.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have he : u.val.1 = 0 := hu
    have he' : u.val.2 = 0 := by
      refine W.monodromy_trace_separates hs z (hq u.property) ?_
      rintro _ ⟨γ, rfl⟩
      rw [← htr _ u.property γ, he, zero_mul, Matrix.trace_zero]
    exact Subtype.ext (Prod.ext he he')
  obtain ⟨L, hL⟩ := P.exists_leftInverse_of_injective hi
  refine ⟨Q.comp L, fun γ => ?_⟩
  let u : U := ⟨t γ, Submodule.subset_span (mem_range_self γ)⟩
  change Q ((L.comp P) u) = Q u
  rw [hL, LinearMap.id_apply]

theorem loopMap_of_subquotient (P : RationalSubquotient r s)
    (h : ∀ γ : Path (M.point z) (M.point z), P.Intertwines (V.transportChange γ).l (W.transportChange γ).l) :
    V.LoopMap W z (P.quotient.l.comp P.restriction.l) :=
  fun γ => P.induced_eq (h γ)

private noncomputable def restrictionMap (P : Matrix (Fin s) (Fin r) ℂ) (A : Matrix (Fin r) (Fin s) ℂ) :
    Mat r →ₗ[ℂ] Mat s where
  toFun T := P * T * A
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem exists_loopMap_of_injective (A : Matrix (Fin r) (Fin s) ℂ) (hi : Function.Injective A.mulVec)
    (h : ∀ γ : Path (M.point z) (M.point z), (V.transportChange γ).l * A = A * (W.transportChange γ).l) :
    ∃ F : Mat r →ₗ[ℂ] Mat s, V.LoopMap W z F := by
  obtain ⟨L, hL⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let P := LinearMap.toMatrix' L
  have he : P * A = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, show P = LinearMap.toMatrix' L from rfl, LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hL v
  refine ⟨restrictionMap P A, fun γ => ?_⟩
  change P * (V.transportChange γ).l * A = _
  rw [Matrix.mul_assoc, h γ, ← Matrix.mul_assoc, he, Matrix.one_mul]

theorem exists_loopMap_of_surjective (P : Matrix (Fin s) (Fin r) ℂ) (hi : Function.Surjective P.mulVec)
    (h : ∀ γ : Path (M.point z) (M.point z), P * (V.transportChange γ).l = (W.transportChange γ).l * P) :
    ∃ F : Mat r →ₗ[ℂ] Mat s, V.LoopMap W z F := by
  obtain ⟨L, hL⟩ := P.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hi)
  let A := LinearMap.toMatrix' L
  have he : P * A = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, show A = LinearMap.toMatrix' L from rfl, LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hL v
  refine ⟨restrictionMap P A, fun γ => ?_⟩
  change P * (V.transportChange γ).l * A = _
  rw [h γ, Matrix.mul_assoc, he, Matrix.mul_one]

end ZilberPink.Coordinates.Variation
