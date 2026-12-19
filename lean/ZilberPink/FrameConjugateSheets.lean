import ZilberPink.FrameConjugateRoot
import ZilberPink.FrameConjugateGood
import ZilberPink.FrameTaylorLocal

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover ArithmeticFrame FrameTaylor
variable {P Q : Finset ℂ} {n : ℕ} {M : Model P n} {N : Model Q n} {σ : ℂ ≃+* ℂ}
    (c : M.Conjugate σ N) {h : M.IsArithmetic} {f : M.Ω → ℂ}

private theorem along_plane (x : M.Ω) :
    ∀ᶠ t in 𝓝 0, (M.π ((M.S.A.chart x).lift ((M.π x).val+t))).val = (M.π x).val+t := by
  let T := M.S.A.chart x
  have ht : Tendsto (fun t : ℂ => (M.π x).val+t) (𝓝 0) (𝓝 (M.π x).val) := by
    simpa using ((continuous_const (y := (M.π x).val)).add continuous_id).tendsto (0:ℂ)
  exact (ht.eventually (T.open_domain.eventually_mem (T.project (M.S.A.mem x)))).mono fun t ht => T.proj _ ht

private theorem separated (hf : Good h f) (x : M.Ω) (ha : IsAlgebraic ℚ (M.π x).val)
    (hs : Separates M f x) (d : ℕ) :
    Related σ d (along M x f) (along N (c.map x) (scalar c f)) := by
  obtain ⟨q,hq,hd⟩ := hf.equation hs
  let a : K := ⟨_,mem_algebraicClosure_iff.mpr ha⟩
  let b : K := ⟨_,mem_algebraicClosure_iff.mpr (hf.regular.algebraic h ha)⟩
  have he (y : N.Ω) : evaluation σ (N.π y).val (scalar c f y) q = 0 := by
    rw [← c.map_symm y,c.proj,scalar_map,evaluate_at,hq,map_zero]
  refine simple_root a b q (hf.along x) ((good c hf).along _) (along_zero ..)
    ((along_zero ..).trans (scalar_map c f x)) ?_ ?_ hd d
  · filter_upwards [along_plane x] with t ht
    have hh := hq ((M.S.A.chart x).lift ((M.π x).val+t))
    rw [ht] at hh
    exact hh
  filter_upwards [along_plane (c.map x)] with t ht
  have hh := he ((N.S.A.chart (c.map x)).lift ((N.π (c.map x)).val+t))
  rw [ht] at hh
  change evaluation σ (σ (M.π x).val + t) _ q = 0
  rw [← c.proj x]
  exact hh

/-- Even when two fiber values coincide, the arithmetic Taylor
coefficients are transported to the chosen conjugate lift. -/
theorem related_good (hf : Good h f) (x : M.Ω) (ha : IsAlgebraic ℚ (M.π x).val) (d : ℕ) :
    Related σ d (along M x f) (along N (c.map x) (scalar c f)) := by
  obtain ⟨g,hg,h₁,h₂⟩ := perturb h f x ha
  have he := (separated c (hf.add hg) x ha h₂ d).sub (separated c hg x ha h₁ d)
  simpa only [along,scalar,comp_apply,map_add,add_sub_cancel_right] using he

end
end ZilberPink.FrameConjugate
