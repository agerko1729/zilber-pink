import ZilberPink.JointDominanceIdeal

/-!
# Two normal subgroup actions on complementary ideals

Finite image on the intersection forces the second
subgroup to centralize the Lie algebra of the first.
The first acts through a finite quotient on any
subsystem centralizing this Lie algebra.
-/

namespace ZilberPink.Coordinates.Variation

open EndHodge Set Function
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)
    (K J : Subgroup (A.M.Loops z))

def FiniteOn : Prop := (V.piMatrices (A.M.point z) '' (K : Set (A.M.Loops z))).Finite

theorem commutes_of_finite_inter [K.Normal] [J.Normal] (h : V.FiniteOn z (K ⊓ J))
    {g : A.M.Loops z} (hg : g ∈ J) {T : Mat r} (ht : T ∈ V.subgroupLie z K) :
    Commute T (V.piMatrices (A.M.point z) g) := by
  let σ := V.piMatrices (A.M.point z)
  let Γ := K.map (V.loopChange z)
  apply (rational_matrixClosure Γ).finite_conjugate_orbit_iff.mp _ T ht
  let F := fun X : Mat r => X * σ g * X⁻¹
  let S := RationalChange.l '' (Γ : Set (RationalChange r))
  have hd : ∀ X ∈ S, X.det ≠ 0 := by rintro _ ⟨e,_,rfl⟩; exact e.det_left_ne_zero
  have hr (i j) : FrameRegular (fun X => F X i j) :=
    FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.entry i l).mul (FrameRegular.const (σ g l k))).mul (FrameRegular.inv_entry k j)
  have hf : (F '' S).Finite := by
    refine (Set.Finite.image (fun X => X * σ g) h).subset ?_
    rintro _ ⟨_,⟨_,⟨t,ht',rfl⟩,rfl⟩,rfl⟩
    have ha : t*g*t⁻¹*g⁻¹ ∈ K := by
      simpa only [mul_assoc] using K.mul_mem ht' (Subgroup.Normal.conj_mem (inferInstance : K.Normal) _ (K.inv_mem ht') g)
    have hb : t*g*t⁻¹*g⁻¹ ∈ J :=
      J.mul_mem (Subgroup.Normal.conj_mem (inferInstance : J.Normal) g hg t) (J.inv_mem hg)
    refine ⟨_,⟨t*g*t⁻¹*g⁻¹,⟨ha,hb⟩,rfl⟩,?_⟩
    rw [V.loopChange_left]
    change σ (t*g*t⁻¹*g⁻¹) * σ g = σ t * σ g * (σ t)⁻¹
    have hi : (σ t)⁻¹ = σ t⁻¹ := Matrix.inv_eq_right_inv (by rw [← map_mul,mul_inv_cancel,map_one])
    rw [← map_mul,inv_mul_cancel_right,map_mul,map_mul,hi]
  change (F '' frameClosure S).Finite
  rwa [image_frameClosure_of_finite hd hr hf]

variable {V z K J} {s : ℕ} {E : IntegralEmbedding (r*r) s}
    (D : (V.based A.smooth z).endomorphisms.Subsystem E)

theorem Subsystem.finiteOn_of_centralizes
    (h : ∀ X ∈ V.subgroupLie z K, ∀ T ∈ matrixSpace E.space, Commute X T) :
    D.variation.FiniteOn z K := by
  let U := (matrixSpace E.space : Set (Mat r))
  let Γ := K.map (V.loopChange z)
  let σ := V.piMatrices (A.M.point z)
  let F : Mat s → Vec s → Mat r := fun X v => E.basisMap (X.mulVec v)
  have hi : Injective F := fun _ _ he => Matrix.ext_iff_mulVec.mpr fun v =>
    E.basisMap_injective (congrFun he v)
  have hv (v : Vec s) : E.basisMap v ∈ U := IntegralEmbedding.basisMap_mem (subspace_matrixSpace E.space).symm v
  have hf := ((rational_matrixClosure Γ).finite_conjugations (U := U) h).image
    (fun f : U → Mat r => fun v : Vec s => f ⟨_,hv v⟩)
  refine (hf.preimage hi.injOn).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  have he : σ g ∈ matrixClosure Γ := by
    rw [← V.loopChange_left]
    exact mem_matrixClosure _ ⟨g,hg,rfl⟩
  refine ⟨_,⟨σ g,he,rfl⟩,funext fun v => ?_⟩
  have ht : (σ g)⁻¹ = σ g⁻¹ := Matrix.inv_eq_right_inv (by rw [← map_mul,mul_inv_cancel,map_one])
  change σ g * E.basisMap v * (σ g)⁻¹ = E.basisMap ((D.variation.piMatrices (A.M.point z) g).mulVec v)
  rw [D.basis_pi, ht]

theorem Subsystem.finiteOn_of_inter [K.Normal] [J.Normal] (h : V.FiniteOn z (K ⊓ J))
    (hE : E.space = subspace (V.subgroupLie z K)) : D.variation.FiniteOn z J := by
  apply (finite_singleton (1 : Mat s)).subset
  rintro _ ⟨g,hg,rfl⟩
  change D.variation.piMatrices (A.M.point z) g = 1
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply E.basisMap_injective
  have hc := V.commutes_of_finite_inter z K J h hg (IntegralEmbedding.basisMap_mem hE v)
  rw [Matrix.one_mulVec,D.basis_pi,← hc.eq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

end
end ZilberPink.Coordinates.Variation
