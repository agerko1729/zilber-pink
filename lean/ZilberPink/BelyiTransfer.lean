import ZilberPink.FiniteOpenOptima
import ZilberPink.PeriodFactorRealization

/-!
# Descent of optimal finiteness from a cofinite cover of a curve
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

namespace ProjectiveModel.RegularInCharts

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hh : ∀ y, (f ⁻¹' {y}).Finite) {r : ℕ} (V : Variation B.M r)

include hh in
theorem optimal_preimage_of_finite {Z : Subvariety A.X}
    (h : hf.imageClosure Z ∈ optima V.data.e (inside univ)) :
    Z ∈ optima (V.pullback hf).data.e (inside univ) := by
  have hd := hf.sdim_imageClosure_of_finite_fibers hh
  have he (Y : Subvariety A.X) : (V.pullback hf).data.e Y = V.data.e (hf.imageClosure Y) := by
    change (V.pullback hf).data.a Y - sdim Y = V.data.a (hf.imageClosure Y) - sdim (hf.imageClosure Y)
    rw [(V.pullback_ranks hf B.smooth Y).2,hd]
  refine ⟨subset_univ _,fun Y _ hy => ?_⟩
  rw [he,he]
  apply h.2 _ (subset_univ _)
  refine lt_of_le_of_ne (closure_mono (image_mono hy.le)) fun hn => ?_
  have ha := sdim_strictMono A.smooth.1 hy
  rw [← hd Z,← hd Y,hn] at ha
  exact lt_irrefl _ ha

include hh in
theorem finiteOptima_of_cofinite_curve (hd : sdim (whole B.X) ≤ 1) (hc : (range f)ᶜ.Finite)
    (h : (optima (V.pullback hf).data.e (inside univ)).Finite) : V.FiniteOptima := by
  letI := A.M.t1
  letI := B.M.t1
  apply V.finiteOptima_of_whole_curve B.smooth hd
  apply (((h.image hf.imageClosure).union (hc.image ZilberPink.point)).insert (whole B.X)).subset
  intro Y hy
  by_cases he : Y = whole B.X
  · exact Or.inl he
  right
  obtain ⟨x,rfl⟩ := eq_point_of_lt_curve B.smooth.1 hd he
  by_cases hx : x ∈ range f
  swap
  · exact Or.inr ⟨x,hx,rfl⟩
  obtain ⟨y,rfl⟩ := hx
  have hp : hf.imageClosure (ZilberPink.point y) = ZilberPink.point (f y) := by
    apply SetLike.coe_injective
    change closure (f '' {y}) = {f y}
    simp
  exact Or.inl ⟨_,hf.optimal_preimage_of_finite hh V (hp.symm ▸ hy),hp⟩

end ProjectiveModel.RegularInCharts
end
end ZilberPink.Coordinates
