import ZilberPink.BelyiExceptions
import ZilberPink.PeriodOrderRepresentation

/-!
# An exceptional fiber after induction on a finite cover
-/

namespace ZilberPink.Coordinates

open Function Set
noncomputable section

namespace ProjectiveModel.RegularInCharts

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem exists_exceptional_push (ho : Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite)
    (hc : IsCoveringMap hf.onPoints) {r : ℕ} (V : Variation A.M r) :
    ∃ W : WeightedVariation B.M 0, V.data.p (whole A.X) ≤ W.V.data.p (whole B.X) ∧
      MapsTo f V.exceptionalPoints W.V.exceptionalPoints := by
  obtain ⟨y⟩ := (inferInstance : Nonempty B.X)
  obtain ⟨q,⟨C⟩⟩ := hf.exists_directImageCharts hc (B.M.point y) (hh y)
  let W := C.push V.endomorphisms
  have h := (C.quotient V.endomorphisms).representation
  have he := hf.imageClosure_whole ho.denseRange
  refine ⟨⟨_,W,rfl⟩,?_,fun x hx => ?_⟩
  · have ht := h.period_le A.smooth (whole A.X)
    rw [V.endomorphisms_period,W.pullback_period hf B.smooth,he] at ht
    exact ht
  letI := A.M.t1
  letI := B.M.t1
  have hp : hf.imageClosure (ZilberPink.point x) = ZilberPink.point (f x) := by
    apply SetLike.coe_injective
    change closure (f '' {x}) = {f x}
    simp
  have ht := h.increment A.smooth (le_whole (ZilberPink.point x))
  rw [V.endomorphisms_orbit,V.endomorphisms_orbit,(W.pullback_ranks hf B.smooth _).2,
    (W.pullback_ranks hf B.smooth _).2,hp,he,W.domain_point,V.domain_point] at ht
  change V.pointOrbitRank x + 2 ≤ V.data.a (whole A.X) at hx
  change W.pointOrbitRank (f x) + 2 ≤ W.data.a (whole B.X)
  omega

end ProjectiveModel.RegularInCharts
end
end ZilberPink.Coordinates
