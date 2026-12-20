import ZilberPink.AffinePointPolynomial
import ZilberPink.AffineBoundaryTest

/-! A single exceptional polynomial in the coordinates downstairs on a finite covering. -/

namespace ZilberPink.Coordinates.AffinePrincipal

open Function Set

variable {d r : ℕ} (p : PrimeChart.Pol d) (hp : p ≠ 0) {B : ModelObj} (V : Variation B.M r)
    {f : B.X → (obj p hp).X}

theorem pointBound_iff_cover_polynomial (hf : B.M.RegularInCharts (obj p hp).M f)
    (hs : Surjective f) (hh : ∀ t, (f ⁻¹' {t}).Finite) :
    V.OpenPointBound ↔ ∃ q : PrimeChart.Pol d, q ≠ 0 ∧ ∀ x,
      V.pointOrbitRank x + d < V.data.a (whole B.X) → MvPolynomial.eval (back p (f x)).val q = 0 := by
  have he : sdim (whole B.X) = sdim (whole (obj p hp).X) := by
    rw [← hf.sdim_imageClosure_of_finite_fibers hh, hf.imageClosure_whole hs.denseRange]
  have hd := he.trans (dimension p hp)
  constructor
  · rintro ⟨U,hu,⟨x,hx⟩,hb⟩
    have hU : Uᶜ ⊂ (whole B.X : Set B.X) := lt_of_le_of_ne (subset_univ _) fun h => h.ge (mem_univ x) hx
    have hn := hf.closure_ne_univ hu.isClosed_compl hU he.le
    obtain ⟨q,hq,hz⟩ := exists_separator p hp isClosed_closure hn
    refine ⟨q,hq,fun t ht => hz (f t) (subset_closure ⟨t,?_,rfl⟩)⟩
    intro h
    have hs' := hb t h
    omega
  rintro ⟨q,hq,hz⟩
  obtain ⟨t,ht⟩ := exists_eval_ne p hp hq
  obtain ⟨x,rfl⟩ := hs t
  refine ⟨_,(closed_zero p hp q).isOpen_compl.preimage hf.continuous,⟨x,ht⟩,fun y hy => ?_⟩
  by_contra! h
  exact hy (hz y (by omega))

end ZilberPink.Coordinates.AffinePrincipal
