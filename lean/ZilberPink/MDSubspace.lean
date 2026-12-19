import ZilberPink.MTQuotientGroup
import ZilberPink.ARRegularHom

/-!
# Matrix coordinates on a complex invariant subspace

Neither the inclusion nor its left inverse needs to be rational.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

structure ComplexEmbedding (r s : ℕ) where
  A : Matrix (Fin r) (Fin s) ℂ
  L : Matrix (Fin s) (Fin r) ℂ
  left_inv : L * A = 1

namespace ComplexEmbedding

variable {r s : ℕ} (E : ComplexEmbedding r s) {T : Mat r} {G : Set (Mat r)}

def space : Submodule ℂ (Vec r) := E.A.mulVecLin.range

theorem exists_space (U : Submodule ℂ (Vec r)) :
    ∃ E : ComplexEmbedding r (Module.finrank ℂ U), E.space = U := by
  let e := (Module.finBasis ℂ U).equivFun.symm
  let A := U.subtype.comp e.toLinearMap
  obtain ⟨L, hL⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
    (Subtype.val_injective.comp e.injective))
  let E : ComplexEmbedding r (Module.finrank ℂ U) :=
    ⟨LinearMap.toMatrix' A, LinearMap.toMatrix' L, by
      rw [← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]⟩
  refine ⟨E, ?_⟩
  have h : E.A.mulVecLin = A := LinearMap.ext fun x => LinearMap.toMatrix'_mulVec A x
  rw [space, h]
  exact le_antisymm (by rintro _ ⟨x, rfl⟩; exact (e x).property)
    (fun x hx => ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩)

theorem leftInverse : Function.LeftInverse E.L.mulVec E.A.mulVec := by
  intro v
  rw [Matrix.mulVec_mulVec, E.left_inv, Matrix.one_mulVec]

theorem mem_space (v : Vec s) : E.A.mulVec v ∈ E.space := ⟨v, rfl⟩

theorem project {v : Vec r} (hv : v ∈ E.space) : E.A.mulVec (E.L.mulVec v) = v := by
  obtain ⟨w, rfl⟩ := hv
  exact congrArg E.A.mulVec (E.leftInverse w)

noncomputable def l : Mat r →ₗ[ℂ] Mat s where
  toFun T := E.L * T * E.A
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem l_apply (T : Mat r) : E.l T = E.L * T * E.A := rfl

@[simp] theorem l_one : E.l 1 = 1 := by rw [l_apply, Matrix.mul_one, E.left_inv]

def Preserves (T : Mat r) : Prop := T * E.A = E.A * E.l T

theorem preserves_iff : E.Preserves T ↔ MapsTo T.mulVec E.space E.space := by
  constructor
  · rintro he _ ⟨v, rfl⟩
    change T.mulVec (E.A.mulVec v) ∈ E.space
    rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec]
    exact E.mem_space _
  · intro he
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [l_apply, ← Matrix.mulVec_mulVec]
    exact (E.project (he (E.mem_space v))).symm

theorem l_mul (X : Mat r) (hT : E.Preserves T) : E.l (X * T) = E.l X * E.l T := by
  rw [l_apply, Matrix.mul_assoc, Matrix.mul_assoc, hT, l_apply E X]
  simp only [Matrix.mul_assoc]

def map (σ : ℂ ≃+* ℂ) : ComplexEmbedding r s :=
  ⟨E.A.map σ, E.L.map σ, by rw [← Matrix.map_mul, E.left_inv, Matrix.map_one _ σ.map_zero σ.map_one]⟩

theorem map_l (σ : ℂ ≃+* ℂ) (T : Mat r) : (E.map σ).l (T.map σ) = (E.l T).map σ := by
  simp only [l_apply, map, Matrix.map_mul]

theorem map_preserves (σ : ℂ ≃+* ℂ) (hG : RationalGroup G) (hE : ∀ X ∈ G, E.Preserves X)
    (hT : T ∈ G) : (E.map σ).Preserves T := by
  have he := hE _ (hG.map_mem σ.symm hT)
  have h : (T.map σ.symm).map σ = T := Matrix.ext fun _ _ => σ.apply_symm_apply _
  rw [← h, Preserves, map_l]
  change _ * E.A.map σ = E.A.map σ * _
  rw [← Matrix.map_mul, he, Matrix.map_mul]

theorem preserves_lie (hE : ∀ X ∈ G, E.Preserves X) (hT : T ∈ lie G) : E.Preserves T := by
  obtain ⟨f, _, hm, hd⟩ := hT
  let L : Mat r →ₗ[ℂ] Matrix (Fin r) (Fin s) ℂ :=
    { toFun := fun X => X * E.A - E.A * E.l X
      map_add' := fun _ _ => by rw [Matrix.add_mul, map_add, Matrix.mul_add]; abel
      map_smul' := fun _ _ => by rw [Matrix.smul_mul, map_smul, Matrix.mul_smul, ← smul_sub]; rfl }
  let F := L.toContinuousLinearMap
  have he : F ∘ f =ᶠ[𝓝 0] fun _ => 0 := hm.mono fun z hz => sub_eq_zero.mpr (hE (f z) hz)
  have hf : HasDerivAt f T 0 := by
    change HasDerivAt (fun z i j => f z i j) (fun i j => T i j) 0
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    rw [← (hd i j).2]
    exact (hd i j).1.differentiableAt.hasDerivAt
  have hx : HasDerivAt (F ∘ f) (L T) 0 := F.hasFDerivAt.comp_hasDerivAt _ hf
  have hz : L T = 0 := by rw [← hx.deriv, he.deriv_eq, deriv_const]
  exact sub_eq_zero.mp hz

end ComplexEmbedding
end ZilberPink.Coordinates
