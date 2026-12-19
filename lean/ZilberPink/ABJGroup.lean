import ZilberPink.ABJWord

/-!
# Detecting a polynomial on a point group by curves

A Zariski dense subset of the group can be reached from
the identity on rational curves of uniformly bounded degree.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

open MatrixWords

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ) {B : Mat r}

theorem curve_test_pointGroup (hB : B.det ≠ 0) (q : MvPolynomial (Fin (r*r)) ℂ)
    (hz : ∀ (D : Polynomial ℂ) (f : ℂ → Mat r), D.eval 0 ≠ 0 → D.eval 1 ≠ 0 →
      CurveBound D (pathDegree w a (r*r)) (EndHodge.pack ∘ f) →
      (∀ t, D.eval t ≠ 0 → f t ∈ pointGroup w a B) → f 0 = 1 →
      MvPolynomial.eval (EndHodge.pack (f 1)) q = 0) :
    ∀ T ∈ pointGroup w a B, MvPolynomial.eval (EndHodge.pack T) q = 0 := by
  let A := fun σ : ℂ ≃+* ℂ => B.map σ
  let W := word (fun σ => splitTorus w a (A σ))
  have hG := rational_pointGroup w a B hB
  have hsub (k : List (ℂ ≃+* ℂ)) : 1 ∈ W k ∧ W k ⊆ pointGroup w a B := by
    induction k with
    | nil => exact ⟨rfl,Set.singleton_subset_iff.mpr hG.one_mem⟩
    | cons i k ih =>
      refine ⟨⟨1,one_mem_split w a (det_map_aut i hB),1,ih.1,one_mul _⟩,?_⟩
      rintro _ ⟨S,hS,T,hT,rfl⟩
      exact hG.mul_mem _ (conjugates_le w a hB i hS) _ (ih.2 hT)
  obtain ⟨l,hl,h⟩ := exists_word_pointGroup w a hB
  let p := rename finProdFinEquiv.symm q
  have he (T : Mat r) : MatrixWords.eval T p = MvPolynomial.eval (EndHodge.pack T) q :=
    eval_rename _ _ _
  have hv (T) (hT : T ∈ W l) : MatrixWords.eval T p = 0 := by
    obtain ⟨D,f,h₀,h₁,hb,hm,he₀,he₁⟩ := curve_in_word w a A l (hsub l).1 hT
    have hd : pathDegree w a l.length ≤ pathDegree w a (r*r) := by unfold pathDegree; gcongr
    have hc : CurveBound D (pathDegree w a (r*r)) (EndHodge.pack ∘ f) := by
      refine ⟨hb.1.trans hd,fun i => ?_⟩
      obtain ⟨q,hq,hv⟩ := hb.2 i
      exact ⟨q,hq.trans hd,hv⟩
    rw [he,← he₁]
    exact hz D f h₀ h₁ hc (fun t ht => (hsub l).2 (hm t ht)) he₀
  intro T hT
  exact (he T).symm.trans ((h ▸ hT).2 p hv)

end
end ZilberPink.Coordinates.Jets
