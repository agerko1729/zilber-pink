import ZilberPink.BKUDetectorInput

/-!
# Small rational spans from integral Hodge bases

Rational coordinates lying in the complex span of integral
vectors already lie in their rational span.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open Set
noncomputable section

variable {r m k : ℕ} {a : Fin r → ℤ} {B : Mat r} {H : ℕ}

private theorem rational_span {b : ℕ} (u : Fin b → Word r m k → ℂ) (hu : ∀ i, IntegralVec (u i))
    {v : Word r m k → ℂ} (hv : IntegralVec v) (hm : v ∈ Submodule.span ℂ (range u)) :
    v ∈ Submodule.span ℚ (range u) := by
  obtain ⟨f,hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have hr (q : ℚ) : f (q:ℂ) = q := LinearMap.congr_fun hf q
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨f ∘ c,funext fun j => ?_⟩
  have hi (i) : (f (c i * u i j) : ℂ) = f (c i) • u i j := by
    obtain ⟨n,hn⟩ := hu i j
    rw [← hn,mul_comm,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
    simp [Algebra.smul_def,mul_comm]
  have hj : (f (v j) : ℂ) = v j := by
    obtain ⟨n,hn⟩ := hv j
    rw [← hn,← Rat.cast_intCast (α := ℂ) n,hr]
  have he : (f ((∑ i, c i • u i) j):ℂ) = (f (v j):ℂ) := by rw [hc]
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,Rat.cast_sum,hi,hj,Function.comp_apply] using he

theorem short_of_basisBound (hB : B.det ≠ 0) (h : BasisBound (hodgeVectors 0 a B m k 0) H) :
    Short (pointGroup 0 a B) m k H := by
  obtain ⟨n,u,_,hu,hb,hs⟩ := h
  intro v hv hf
  have hi (i) := (hodge_iff_fixed hB _).mp (hu i)
  have he := rational_span u (fun i => (hi i).1) hv (hs ((hodge_iff_fixed hB _).mpr ⟨hv,hf⟩))
  refine Submodule.span_mono ?_ he
  rintro _ ⟨i,rfl⟩
  exact ⟨(hi i).1,(hi i).2,hb i⟩

theorem short_of_pointHeight (hB : B.det ≠ 0) (h : pointBasisHeight 0 a B ≤ H) :
    let t := basisFormats r (MatrixWords.characterDegree 0 a)
    Short (pointGroup 0 a B) t.1 t.2 H := by
  intro t
  exact short_of_basisBound hB (((basisHeight_spec 0 a B t.1 t.2).2 _ le_rfl 0).mono h)

end
end ZilberPink.Coordinates.Tensor.BKUDetector
