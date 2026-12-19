import ZilberPink.LoopProjectionPiece

/-!
# Pulling back a finite covering so that all lifted loops close
-/

namespace ZilberPink.Coordinates.LoopProjection

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel MvPolynomial
variable {X : Type} [TopologicalSpace X]
    {n d k : ℕ} {M : ProjectiveModel X n} (G : M.CoverProjection d)

variable {Ω : Type} [TopologicalSpace Ω] {π : Ω → M.Points} [IrreducibleSpace X]

/-- No connectedness of the topological covering is assumed. -/
theorem dominant_closed (h : AffineLoopRealization) [T2Space Ω] (hπ : IsCoveringMap π)
    (hf : ∀ x, (π ⁻¹' {x}).Finite) :
    ∃ (B : ModelObj) (b : B.X → X) (hb : B.M.RegularInCharts M b),
      DenseRange b ∧ ∀ (x : B.M.Points) (γ : Path x x) (τ : unitInterval → Ω),
        Continuous τ → (∀ t, π (τ t) = hb.onPoints (γ t)) → τ 1 = τ 0 := by
  obtain ⟨d,⟨G⟩⟩ := M.exists_coverProjection
  obtain ⟨k,S,f,hS,hs,ha,hh⟩ := h G.ne_zero (push_cover G π hπ) (push_finite G π hf)
  obtain ⟨B,a,b,hc,hb,hd,he⟩ := exists_piece G hS hs ha
  refine ⟨B,b,hb,hd,fun x γ τ hτ hp => ?_⟩
  let v := fun x : B.M.Points => a (B.M.value x)
  let p := fun x : B.M.Points => (⟨left (v x).val,(v x).property.1⟩ : S)
  have hl : Continuous p :=
    (continuous_pi (fun j => (continuous_apply (Fin.castAdd n j)).comp
      (continuous_subtype_val.comp hc))).subtype_mk _
  have H (t : unitInterval) : π (τ t) = (pick G hs (v (γ t))).val :=
    (hp t).trans (congrArg M.point (he (B.M.value (γ t))))
  let u := fun t => (⟨τ t,show π (τ t) ∈ source G from (H t).symm ▸ (pick G hs (v (γ t))).property⟩ : space G π)
  have ht (t : unitInterval) : (push G π (u t)).val = ((γ.map hl) t).val ∘ f := by
    have hv : restrict G π (u t) = pick G hs (v (γ t)) := Subtype.ext (H t)
    change (G.proj (restrict G π (u t))).val = left (v (γ t)).val ∘ f
    rw [hv,(pick_eq G hs (v (γ t))).1]
  exact congrArg Subtype.val (hh (p x) (γ.map hl) u (hτ.subtype_mk _) ht)
end
end ZilberPink.Coordinates.LoopProjection
