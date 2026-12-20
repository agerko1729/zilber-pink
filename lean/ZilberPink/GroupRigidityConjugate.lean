import ZilberPink.ConjugateClosureReturn

/-! Fixed vectors of the normalized conjugate representation descend to the Betti representation. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Fuchsian Fuchsian.ConjugateReturn Fuchsian.Infinitesimal AffineLine PathCover
variable {P : Finset ℂ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (x : punctured P) (C : Realization V A) (σ : ArithmeticAut)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A)

theorem fixed_of_conjugate (hx : IsAlgebraic ℚ x.val) (v : Vec r)
    (h : ∀ g, (conjugateRep x C σ hp ha g).mulVec v = v) :
    ∀ e ∈ V.monodromyGroup (of x.val x.property), e.l.mulVec (σ.symm ∘ v) = σ.symm ∘ v := by
  let T : TensorAction r r := ⟨id,TensorAction.IntegralEntry.matrix,rfl,fun _ _ => rfl⟩
  have hh (γ : Path x x) :
      (T.F (returnMatrix (conjugate σ A) γ (σ.toRingHom.mapMatrix (initial x C)))).mulVec v = v := by
    have he := h (.fromPath (.mk γ))
    rwa [conjugateRep,returnRep_loop] at he
  have he (M : Mat r) : σ.symm.toRingHom.mapMatrix (σ.toRingHom.mapMatrix M) = M :=
    Matrix.ext fun i j => σ.symm_apply_apply (M i j)
  have he' : conjugate σ.symm (conjugate σ A) = A := by
    funext z
    change σ.symm.toRingHom.mapMatrix (conjugate σ A (σ z)) = A z
    rw [conjugate_apply,he]
  have hA : AnalyticOnNhd ℂ (conjugate σ.symm (conjugate σ A)) (punctured P) := by
    rw [he']
    exact fun _ ht => C.analytic_connection ht
  intro e he''
  have hm : e.l ∈ range (V.loopMatrices (classicalLine P) x) := by
    rw [V.loopMatrices_range]
    exact ⟨e,he'',rfl⟩
  obtain ⟨g,hg⟩ := hm
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  have hv := T.preserves hp hx (initial_map_det x C σ) (conjugate_analytic hp C ha σ)
    (C.conjugate_logarithmicEnds ha hp σ) σ.symm hA v hh γ
  rwa [he',he,initial,C.returnMatrix_eq_betti γ,hγ,hg] at hv

end
end ZilberPink.GroupRigidity
