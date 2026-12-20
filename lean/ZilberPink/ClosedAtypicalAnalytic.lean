import ZilberPink.ClosedAtypicalModel
import ZilberPink.ZilberPinkFactors

/-!
# The analytic version without a supplied algebraic period model
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {z : B.X}
  {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)

theorem countable_atypicalBySheaf : (V.atypicalBySheaf B.smooth hg hl).Countable := by
  have h : V.pathSpecial.Countable := by
    rw [V.pathSpecial_eq_smooth B.smooth]
    exact V.countable_special_smooth B.smooth (V.closedTransported B.smooth)
  exact h.mono (fun _ hY => hY.1)

theorem atypicalBySheaf_ne_univ : locus (V.atypicalBySheaf B.smooth hg hl) ≠ univ := by
  intro he
  obtain ⟨Y,hY,hy⟩ := covered_by_one B (V.countable_atypicalBySheaf (B:=B) hg hl) (Y:=whole B.X)
    (he.symm ▸ subset_univ _)
  rw [le_antisymm (le_whole Y) hy] at hY
  have hh (d : ℤ) : V.SheafDefect B.smooth hg hl (whole B.X) d ↔ d = V.data.δ (whole B.X) :=
    (V.sheafDefect_iff B.smooth hg hl _ _).trans (V.geometricDefect_iff B.smooth hg hl _ _)
  rcases hY.2 with ⟨d,e,hd,he',hde⟩ | hn
  · exact hde.ne (((hh d).mp hd).trans ((hh e).mp he').symm)
  obtain ⟨_,_,_,p,_,⟨y,hy,hp⟩,_⟩ := (hh _).mpr rfl
  exact hn y hy ⟨p,hp⟩

end Variation

/-- A formulation with no separate algebraic period-model hypothesis. -/
theorem closed_analytic_locus_iff :
    (∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
      (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel B.smooth z Γ),
        IsClosed (locus (D.atlas.atypicalBySheaf B.smooth hg hl.domain))) ↔ PairProjector.ComplexEstimate := by
  rw [← analyticZilberPink_iff_pairProjectors]
  constructor
  · intro h B r D z Γ hg hl
    exact (closed_locus_iff_finite B (D.atlas.countable_atypicalBySheaf (B:=B) hg hl.domain)).mp
      (h B r D z Γ hg hl)
  intro h B r D z Γ hg hl
  exact (finiteLocus_of_finite_max B.smooth.1 _ (h B r D z Γ hg hl).finite_maximal).2.2

end
end ZilberPink.Coordinates
