import ZilberPink.ABJParam
import ZilberPink.PointGroupWords

/-!
# Rational curves of bounded degree in a product of tori
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

open MatrixWords

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ)

def pathDegree (k : ℕ) : ℕ := (k*characterDegree w a+1)*(k*2+1)

theorem curve_in_word {ι : Type} (A : ι → Mat r) (l : List ι) {X Y : Mat r}
    (hx : X ∈ word (fun i => splitTorus w a (A i)) l)
    (hy : Y ∈ word (fun i => splitTorus w a (A i)) l) :
    ∃ (D : Polynomial ℂ) (f : ℂ → Mat r), D.eval 0 ≠ 0 ∧ D.eval 1 ≠ 0 ∧
      CurveBound D (pathDegree w a l.length) (EndHodge.pack ∘ f) ∧
      (∀ t, D.eval t ≠ 0 → f t ∈ word (fun i => splitTorus w a (A i)) l) ∧ f 0 = X ∧ f 1 = Y := by
  obtain ⟨U,hu,hU⟩ := (mem_word_iff w a A l X).mp hx
  obtain ⟨V,hv,hV⟩ := (mem_word_iff w a A l Y).mp hy
  obtain ⟨D,g,h₀,h₁,hd,hg,he,hf⟩ := exists_parameter_curve U V hu hv
  let b := l.length * characterDegree w a + 1
  let f := fun t => value w a A l (fun i => g t ∘ torusIndex i)
  have hb (t) : (D^b).eval t ≠ 0 ↔ D.eval t ≠ 0 := by
    rw [Polynomial.eval_pow,show b = l.length * characterDegree w a + 1 from rfl,pow_succ,mul_ne_zero_iff]
    exact ⟨And.right,fun h => ⟨pow_ne_zero _ h,h⟩⟩
  refine ⟨D^b,f,(hb _).mpr h₀,(hb _).mpr h₁,⟨Polynomial.natDegree_pow_le_of_le b hd.1,?_⟩,
    fun t ht => (mem_word_iff w a A l _).mpr ⟨_,hg t ((hb t).mp ht),rfl⟩,?_,?_⟩
  · intro i
    let j := (finProdFinEquiv.symm i).1
    let k := (finProdFinEquiv.symm i).2
    have hdeg : (wordEntry w a A l torusIndex j k).totalDegree ≤ b :=
      (degree_wordEntry w a A l _ _ _).trans (Nat.le_succ _)
    obtain ⟨p,hp,hev⟩ := hd.clear hdeg
    refine ⟨p,hp,fun t ht => ?_⟩
    have ht' := (hb _).mp ht
    rw [hev t ht',Polynomial.eval_pow,eval_wordEntry w a A l _ _ (hg _ ht')]
    rfl
  · exact (congrArg (value w a A l) he).trans hU
  · exact (congrArg (value w a A l) hf).trans hV

end
end ZilberPink.Coordinates.Jets
