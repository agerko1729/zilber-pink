import ZilberPink.MultisectionAdjoint
import ZilberPink.MLSmooth
import ZilberPink.MRMoving

/-!
# Embedding the original moving system

A complement to the kernel of the projected matrix map
gives a unique lift of each infinitesimal monodromy operator.
The lift commutes with all source loops.
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

variable {A B : ModelObj} {r s k : ℕ} {V : Variation A.M r} {W : Variation B.M s}
    {z : A.X} {w : B.X} (E : V.MonodromySplit A.smooth z) (U : Variation A.M k)

theorem Variation.MonodromySplit.exists_inclusion_of_adjoint (P : Vec k →ₗ[ℂ] Mat r)
    (hr : lieSpace (V.rational_algebraicMonodromy z) ≤ P.range)
    (h : ∀ g v, P ((U.piMatrices (A.M.point z) g).mulVec v) =
      V.piMatrices (A.M.point z) g * P v * V.piMatrices (A.M.point z) g⁻¹) :
    ∃ X : Matrix (Fin k) (Fin E.s) ℂ, Injective X.mulVec ∧
      ∀ g, U.piMatrices (A.M.point z) g * X = X * E.moving.variation.piMatrices (A.M.point z) g := by
  have hi : ∀ e ∈ U.monodromyGroup z, MapsTo e.l.mulVec P.ker P.ker := by
    rintro _ ⟨γ,rfl⟩ v hv
    let g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
    change P ((U.piMatrices (A.M.point z) g).mulVec v) = 0
    rw [h g v,show P v = 0 from hv,mul_zero,zero_mul]
  obtain ⟨D,hd,hm⟩ := U.monodromy_complement A.smooth z P.ker hi
  have he {u v : Vec k} (hu : u ∈ D) (hv : v ∈ D) (h : P u = P v) : u = v :=
    sub_eq_zero.mp (Submodule.disjoint_def.mp hd.disjoint _ (show P (u-v) = 0 by rw [map_sub,h,sub_self]) (D.sub_mem hu hv))
  have hex (x : Vec E.s) : ∃ v ∈ D, P v = E.E.basisMap x := by
    obtain ⟨v,hv⟩ := hr (IntegralEmbedding.basisMap_mem E.monodromy x)
    have ht : v ∈ P.ker ⊔ D := by rw [hd.sup_eq_top]; trivial
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
    refine ⟨b,hb,?_⟩
    simpa only [map_add,show P a = 0 from ha,zero_add] using hv
  choose f hf hP using hex
  let T : Vec E.s →ₗ[ℂ] Vec k :=
    { toFun := f
      map_add' := fun u v => he (hf _) (D.add_mem (hf u) (hf v)) (by simp only [hP,map_add])
      map_smul' := fun c u => he (hf _) (D.smul_mem c (hf u)) (by simp only [hP,map_smul,RingHom.id_apply]) }
  let X := LinearMap.toMatrix' T
  have hX (u : Vec E.s) : X.mulVec u = f u := LinearMap.toMatrix'_mulVec _ _
  refine ⟨X,fun u v h => E.E.basisMap_injective ?_,fun g => Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  · simpa only [hX,hP] using congrArg P h
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hX,hX]
  refine he ?_ (hf _) (by rw [h,hP,hP,E.moving.basis_pi])
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  exact hm _ ⟨γ,rfl⟩ (hf v)

namespace PowerProjection

variable {G : Type} [Group G] {i : A.M.Loops z →* G} {j : B.M.Loops w →* G}
    (Q : PowerProjection i j (V.piMatrices (A.M.point z)) (W.piMatrices (B.M.point w)))

theorem exists_inclusion (hj : Surjective j) {K : IntegralEmbedding (s*s) k}
    (D : (W.based B.smooth w).endomorphisms.Subsystem K) (hK : K.space = EndHodge.subspace (W.powerSpan w Q.d))
    (hU : ∀ g l, i g = j l → U.piMatrices (A.M.point z) g = D.variation.piMatrices (B.M.point w) l) :
    ∃ X : Matrix (Fin k) (Fin E.s) ℂ, Injective X.mulVec ∧
      ∀ g, U.piMatrices (A.M.point z) g * X = X * E.moving.variation.piMatrices (A.M.point z) g := by
  refine E.exists_inclusion_of_adjoint U (Q.P.comp K.basisMap) ?_ (fun g v => ?_)
  · rw [LinearMap.range_comp,IntegralEmbedding.basisMap_range hK]
    exact Q.lie_le_map hj
  obtain ⟨l,hl⟩ := hj (i g)
  rw [hU g l hl.symm,LinearMap.comp_apply,D.basis_pi]
  exact Q.commutes hl.symm (IntegralEmbedding.basisMap_mem hK v)

end PowerProjection
end
end ZilberPink.Coordinates
