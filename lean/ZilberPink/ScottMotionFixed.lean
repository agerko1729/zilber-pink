import ZilberPink.ScottMotionMeridian
import ZilberPink.MovingPuncturesReturn
import ZilberPink.ReturnTraceOne
import ZilberPink.MLSpan

/-! Ordinary moved returns remain in the original algebraic monodromy group and preserve fixed vectors in both directions. -/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {N : PolMat r}

open Energy.Characters

variable {V : Variation (model P) r} {x : punctured P}
    (C : Realization V A) (h : NormalSplit P A d) (σ : ArithmeticAut)
    {y : punctured (P.image σ)} (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩) (hy : σ x.val = y.val)

include hy in
theorem moved_mem (g : FundamentalGroup (punctured P) x) :
    moved C h σ e g ∈ V.algebraicMonodromy (of x.val x.property) := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (e.loops g).toPath
  change FundamentalGroup.fromPath (.mk γ) = e.loops g at hγ
  change returnRep (analytic_image h σ) y (initial_map_det x C σ) (e.loops g) ∈ _
  rw [←hγ,returnRep_loop]
  exact moving_mem_monodromy x C σ h.fitted.logarithmicEnds Subset.rfl hy (analytic_image h σ) γ

include hy in
theorem moved_span :
    Submodule.span ℂ (range (moved C h σ e)) ≤ Submodule.span ℂ (range (V.loopMatrices (classicalLine P) x)) := by
  rw [V.loopMatrices_range]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,rfl⟩
  exact MatrixWords.affine_mem_span (moved_mem C h σ e hy g).2

include hy in
theorem moved_fixed (v : Vec r) (hv : ∀ g, (moved C h σ e g).mulVec v = v) :
    ∀ a ∈ V.monodromyGroup (of x.val x.property), a.l.mulVec (σ.symm ∘ v) = σ.symm ∘ v := by
  let T : TensorAction r r := ⟨id,TensorAction.IntegralEntry.matrix,rfl,fun _ _ => rfl⟩
  have hh (γ : Path y y) :
      (T.F (returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix (initial x C)))).mulVec v = v := by
    obtain ⟨g,hg⟩ := e.loops.surjective (.fromPath (.mk γ))
    have he := hv g
    change (returnRep (analytic_image h σ) y (initial_map_det x C σ) (e.loops g)).mulVec v = v at he
    rwa [hg,returnRep_loop] at he
  have he (M : Mat r) : σ.symm.toRingHom.mapMatrix (σ.toRingHom.mapMatrix M) = M :=
    Matrix.ext fun i j => σ.symm_apply_apply (M i j)
  have he' : conjugate σ.symm (conjugate σ A) = A := by
    funext z
    change σ.symm.toRingHom.mapMatrix (conjugate σ A (σ z)) = A z
    rw [conjugate_apply,he]
  have hA : AnalyticOnNhd ℂ (conjugate σ.symm (conjugate σ A)) (punctured P) := by
    rw [he']
    exact fun _ ht => C.analytic_connection ht
  have hP : (P.image σ).image σ.symm ⊆ P := by
    rw [Finset.image_image,show σ.symm ∘ σ = id from funext σ.symm_apply_apply,Finset.image_id]
  intro a ha
  obtain ⟨g,hg⟩ := (V.loopMatrices_range (classicalLine P) x).superset ⟨a,ha,rfl⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  have hk := T.preserves_moving (initial_map_det x C σ) (analytic_image h σ)
    (normal_image h σ).fitted.logarithmicEnds σ.symm hP (hy ▸ σ.symm_apply_apply x.val) hA v hh γ
  rwa [he',he,initial,C.returnMatrix_eq_betti γ,hγ,hg] at hk

end
end ZilberPink.ScottMotion
