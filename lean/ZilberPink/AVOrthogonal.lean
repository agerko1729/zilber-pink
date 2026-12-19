import ZilberPink.AVVariation

/-!
# Orthogonal complements inside a larger subsystem

In a marking with pairing `Q`, the complement consists of vectors
of the larger system pairing to zero with the smaller one.
-/

namespace ZilberPink.Coordinates.IntegralEmbedding

open Set

variable {r s t : ℕ} (E : IntegralEmbedding r s) (F : IntegralEmbedding r t)

theorem space_map (σ : ℂ ≃+* ℂ) {v : Vec r} (hv : v ∈ E.space) : σ ∘ v ∈ E.space := by
  obtain ⟨u, rfl⟩ := hv
  refine ⟨σ ∘ u, funext fun i => ?_⟩
  have he : σ (E.A.mulVec u i) = (E.A.map σ).mulVec (σ ∘ u) i := σ.toRingHom.map_mulVec E.A u i
  rw [E.rational_A] at he
  exact he.symm

theorem project_inclusion (h : E.space ≤ F.space) : F.A * F.L * E.A = E.A := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact F.project (h (E.mem_space v))

variable (Q : Matrix (Fin r) (Fin r) ℚ)

noncomputable def relativeOrthogonal : Submodule ℂ (Vec r) :=
  F.space ⊓ (E.A.transpose * Q.map (algebraMap ℚ ℂ)).mulVecLin.ker

theorem mem_relativeOrthogonal {v : Vec r} : v ∈ E.relativeOrthogonal F Q ↔
    v ∈ F.space ∧ ∀ u ∈ E.space, pairing Q u v = 0 := by
  have he (u : Vec s) : pairing Q (E.A.mulVec u) v =
      dotProduct u ((E.A.transpose * Q.map (algebraMap ℚ ℂ)).mulVec v) := by
    rw [pairing_eq_dotProduct, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u, Matrix.vecMul_transpose]
  change (_ ∧ (E.A.transpose * Q.map (algebraMap ℚ ℂ)).mulVec v = 0) ↔ _
  constructor
  · rintro ⟨hv,hz⟩
    refine ⟨hv, fun _ ⟨u,hu⟩ => ?_⟩
    rw [← hu, Matrix.mulVecLin_apply, he, hz, dotProduct_zero]
  · rintro ⟨hv,hp⟩
    refine ⟨hv,funext fun i => ?_⟩
    have h := hp _ (E.mem_space (Pi.single i 1))
    simpa only [he, single_one_dotProduct, Pi.zero_apply] using h

theorem rational_relativeOrthogonal (σ : ℂ ≃+* ℂ) (v : Vec r) (hv : v ∈ E.relativeOrthogonal F Q) :
    σ ∘ v ∈ E.relativeOrthogonal F Q := by
  let N := E.A.transpose * Q.map (algebraMap ℚ ℂ)
  have he : N.map σ = N := by
    have h : (Q.map (algebraMap ℚ ℂ)).map σ = Q.map (algebraMap ℚ ℂ) := by ext; simp
    simp only [N, Matrix.map_mul, Matrix.transpose_map, E.rational_A, h]
  refine ⟨F.space_map σ hv.1, ?_⟩
  change N.mulVec (σ ∘ v) = 0
  have hz : N.mulVec v = 0 := hv.2
  funext i
  have hc : σ (N.mulVec v i) = (N.map σ).mulVec (σ ∘ v) i := σ.toRingHom.map_mulVec N v i
  simpa only [he, hz, Pi.zero_apply, map_zero] using hc.symm

theorem maps_relativeOrthogonal {T : Mat r} (hF : MapsTo T.mulVec F.space F.space)
    (hE : E.space ≤ E.space.map T.mulVecLin)
    (hT : ∀ u v, pairing Q (T.mulVec u) (T.mulVec v) = pairing Q u v) :
    MapsTo T.mulVec (E.relativeOrthogonal F Q) (E.relativeOrthogonal F Q) := by
  intro v hv
  obtain ⟨hv,hp⟩ := (E.mem_relativeOrthogonal F Q).mp hv
  refine (E.mem_relativeOrthogonal F Q).mpr ⟨hF hv,fun u hu => ?_⟩
  obtain ⟨y,hy,rfl⟩ := hE hu
  exact (hT _ _).trans (hp _ hy)

theorem relativeOrthogonal_eq {P : MTQuotient r s} (hu : IsUnit ((E.form Q).map (algebraMap ℚ ℂ)).det)
    (hp : (E.form Q).map (algebraMap ℚ ℂ) * P.q = E.A.transpose * Q.map (algebraMap ℚ ℂ)) :
    E.relativeOrthogonal F Q = F.space ⊓ P.q.mulVecLin.ker := by
  unfold relativeOrthogonal
  rw [← hp]
  congr 1
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
  exact (map_eq_zero_iff ((E.form Q).map (algebraMap ℚ ℂ)).mulVecLin
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hu)))

theorem projection_split {P : Matrix (Fin s) (Fin r) ℂ} (hp : P * E.A = 1) (hl : E.space ≤ F.space) :
    Disjoint E.space (F.space ⊓ P.mulVecLin.ker) ∧ E.space ⊔ (F.space ⊓ P.mulVecLin.ker) = F.space := by
  have he (v : Vec s) : P.mulVec (E.A.mulVec v) = v := by rw [Matrix.mulVec_mulVec, hp, Matrix.one_mulVec]
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ ⟨v,rfl⟩ ⟨_,hv⟩
    change P.mulVec (E.A.mulVec v) = 0 at hv
    rw [he] at hv
    rw [hv, map_zero]
  · refine le_antisymm (sup_le hl inf_le_left) (fun v hv => ?_)
    have hm := E.mem_space (P.mulVec v)
    refine Submodule.mem_sup.mpr ⟨_,hm,v - E.A.mulVec (P.mulVec v),⟨F.space.sub_mem hv (hl hm),?_⟩,by abel⟩
    change P.mulVec (v - E.A.mulVec (P.mulVec v)) = 0
    rw [Matrix.mulVec_sub, he, sub_self]

end ZilberPink.Coordinates.IntegralEmbedding
