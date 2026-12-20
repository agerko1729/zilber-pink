import ZilberPink.LevelReturnLabels

/-!
# Accumulating polynomial zeros on a punctured-plane cover
-/

namespace ZilberPink.RiemannCover.Model

open Set Function Filter Metric PathCover Coordinates PrimeChart MvPolynomial
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) [ConnectedSpace M.Ω]

theorem polynomial_zero_of_accumulation (p : Pol (n+1)) {x : Vec (n+1)} (hx : x ∈ M.F.affine)
    (hz : eval x p = 0) (h : ∃ᶠ y in 𝓝 x, y ∈ M.F.affine ∧ y ≠ x ∧ eval y p = 0) :
    ∀ t ∈ M.F.affine, eval t p = 0 := by
  let S := {t ∈ M.F.affine | eval t p = 0}
  let w : S := ⟨x,hx,hz⟩
  let f : S → M.Ω := fun t => M.F.affineEquiv.symm ⟨t.val,t.property.1⟩
  have hc : Continuous f := M.F.affineEquiv.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have he (s : S) : M.F.pos (f s) = s.val := congrArg Subtype.val (M.F.affineEquiv.apply_symm_apply _)
  have hn : ∃ᶠ t in 𝓝 w, f t ≠ f w := by
    by_contra! ho
    rw [nhds_subtype] at ho
    obtain ⟨U,hU,hs⟩ := mem_comap.mp ho
    obtain ⟨t,⟨ht,hn,hz⟩,hu⟩ := (h.and_eventually hU).exists
    let s : S := ⟨t,ht,hz⟩
    exact hn ((he s).symm.trans ((congrArg M.F.pos (hs (show s.val ∈ U from hu))).trans (he w)))
  have hg := Sheets.Controlled.polynomial M.F.controlled_pos p
  have hh : ∀ t, eval (M.F.pos t) p = 0 := LevelReturn.controlled_zero M hg hc.continuousAt hn
    (.of_forall fun t => (he t).symm ▸ t.property.2)
  intro t ht
  obtain ⟨y,hy⟩ := M.F.realized ⟨t,ht⟩
  exact (congrArg (fun t : Vec (n+1) => MvPolynomial.eval t p) (show t = M.F.pos y from hy.symm)).trans (hh y)

end
end ZilberPink.RiemannCover.Model
