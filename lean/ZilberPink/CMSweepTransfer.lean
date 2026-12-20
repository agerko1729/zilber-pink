import ZilberPink.TriangleCuspPoints
import ZilberPink.RelativePointFiniteness

/-!
# Sufficient transfer inequalities for isolated point drops

The two comparisons concern only nonarithmetic isolated point drops.
For a fixed variation either comparison holds off a proper closed
subset under optimal finiteness. The stronger comparison is automatic
when all special subvarieties are arithmetic.
-/

namespace ZilberPink.Coordinates.CMSweep

open Set Legendre.TriangleCusp
noncomputable section
variable {S : ModelObj} {r : ℕ} (hs : S.M.StableOverAlgebraics) (V : Variation S.M r)

/-- Points on which the orbit rank loss shrinks upon passing to both arithmetic envelopes. -/
def lostRank (Y : Subvariety S.X) : Set S.X :=
  {x ∈ V.maximalDropsIn Y | ¬ Chow.DefinedOverAlgebraics S.M.chow {x} ∧
    V.data.a (hs.envelope Y) - V.data.a (hs.envelope (point x)) < V.data.a Y - V.pointOrbitRank x}

def GenericLoss : Prop :=
  ∀ Y, V.data.p Y = sdim Y → ¬(Y : Set S.X) ⊆ closure (lostRank hs V Y)

def GenericTransfer : Prop :=
  ∀ Y, V.data.p Y = sdim Y → ∃ E : Set S.X, IsClosed E ∧ ¬(Y : Set S.X) ⊆ E ∧
    ∀ x ∈ V.maximalDropsIn Y, x ∉ E → ¬ Chow.DefinedOverAlgebraics S.M.chow {x} →
      V.data.e (hs.envelope (point x)) < V.data.e (hs.envelope Y)

theorem loss_of_finite (h : V.FiniteOptima) : GenericLoss hs V :=
  fun Y hp hh => V.finiteOptima_iff_relativePoints.mp h Y hp
    (hh.trans (closure_mono (fun _ hx => hx.1)))

theorem loss_of_arithmeticSpecials (h : V.ArithmeticSpecials) : GenericLoss hs V := by
  intro Y _
  have he : lostRank hs V Y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨_,_,hh⟩
    rw [h.domain_envelope hs,h.domain_envelope hs,V.domain_point] at hh
    exact hh.false
  rw [he,closure_empty]
  exact fun hh => Y.isIrreducible.1.ne_empty (subset_empty_iff.mp hh)

theorem generic_transfer (h : GenericLoss hs V) : GenericTransfer hs V := by
  intro Y hp
  obtain ⟨E,hE,he,hd⟩ := ModelObj.generic_dimension_gain hs Y
  have hh := bounds_join ⟨hE,he.not_ge⟩ ⟨isClosed_closure,h Y hp⟩
  refine ⟨_,hh.1,hh.2,fun x hx hn ha => ?_⟩
  have hd' := hd (point x) (singleton_subset_iff.mpr hx.1) (fun he => hn (Or.inl (he rfl)))
  have hr : ¬V.data.a (hs.envelope Y) - V.data.a (hs.envelope (point x)) < V.data.a Y - V.pointOrbitRank x :=
    fun he => hn (Or.inr (subset_closure ⟨hx,ha,he⟩))
  have ht := hx.2.1
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim,V.domain_point] at ht
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim]
  omega

theorem finite_of_transfer (ht : GenericTransfer hs V)
    (ha : ∀ Y : Subvariety S.X, Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X) → V.BoundsArithmeticDrops Y) :
    V.FiniteOptima := by
  apply V.finiteOptima_iff_relativePoints.mpr
  intro Y hp
  obtain ⟨D,hD,hd,hsub⟩ := ha (hs.envelope Y) (hs.envelope_defined Y)
  obtain ⟨σ,hσ⟩ := hs.exists_outside hD hd.not_ge
  obtain ⟨E,hE,he,hg⟩ := ht Y hp
  let F := hs.act σ ⁻¹' D
  have hf : IsClosed F := hD.preimage (hs.act σ).continuous
  have hn : ¬(Y : Set S.X) ⊆ F := fun h => hσ (image_subset_iff.mpr h)
  obtain ⟨G,hG,hG',hdim⟩ := ModelObj.generic_dimension_gain hs Y
  have hh := bounds_join ⟨hG,hG'.not_ge⟩ (bounds_join ⟨hE,he⟩ ⟨hf,hn⟩)
  refine fun hy => hh.2 (hy.trans (closure_minimal ?_ hh.1))
  intro x hx
  by_cases h₁ : x ∈ G
  · exact Or.inl h₁
  by_cases h₂ : x ∈ E
  · exact Or.inr (Or.inl h₂)
  have hxY : point x ≤ Y := singleton_subset_iff.mpr hx.1
  have hv : V.data.e (hs.envelope (point x)) < V.data.e (hs.envelope Y) := by
    by_cases hX : Chow.DefinedOverAlgebraics S.M.chow {x}
    · have h₃ := (hs.envelope_eq_iff (point x)).mpr hX
      have hd' := hdim (point x) hxY (fun he => h₁ (he rfl))
      rw [h₃] at hd' ⊢
      have hr := V.domain_mono (hs.le_envelope Y)
      have hl := hx.2.1
      simp only [Variation.source_defect_sdim] at hl ⊢
      omega
    exact hg x hx h₂ hX
  have hz := hs.envelope_le (hs.envelope_defined Y) (hxY.trans (hs.le_envelope Y))
  exact Or.inr (Or.inr (hsub _ hz (hs.envelope_defined _) hv
    (hs.mapsTo_envelope (point x) σ (hs.le_envelope (point x) rfl))))

end
end ZilberPink.Coordinates.CMSweep
