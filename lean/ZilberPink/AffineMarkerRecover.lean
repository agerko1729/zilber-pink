import ZilberPink.AffineMarkerReader

/-!
# Holomorphic recovery of each original coordinate in a quotient chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal

open PrimeChart MvPolynomial
variable {d : ℕ} (p : Pol d)

namespace Markers

open Legendre

open DomainQuotient
variable {p} {hp : p ≠ 0} {r : ℕ} {V : Variation (base p hp).M r} {z : (base p hp).X}
  {Γ : Subgroup (RationalChange r)} {hg : V.monodromyGroup z ≤ Γ}

theorem Reader.recover (R : Reader V hg) (x : (base p hp).M.Points) {k : ℕ}
    (L : EmbeddingChart (V.hodgePeriodMap hg (base p hp).smooth x) k) (j : Fin d) :
    ∃ b : Vec k → ℂ, AnalyticAt ℂ b (L.coord (V.hodgePeriodMap hg (base p hp).smooth x)) ∧
      ∀ᶠ u in 𝓝 x, b (L.coord (V.hodgePeriodMap hg (base p hp).smooth u)) =
        ((points (cut p)).symm u).val j := by
  let f := V.hodgePeriodMap hg (base p hp).smooth
  let t := fun u : (base p hp).M.Points => ((points (cut p)).symm u).val j
  have hc : Continuous t := (continuous_apply j).comp (continuous_subtype_val.comp (points (cut p)).symm.continuous)
  obtain ⟨i,b,hb,hi⟩ := Translates.inverse (good p ((points (cut p)).symm x) j)
  let a : Index d := some (j,i)
  have he (u) : R.read a (f u) = jInvariant (Translates.shift (t u) i) := by
    have hh := R.eval a ((base p hp).M.value u)
    change R.read a (f u) = values p ((points (cut p)).symm u) a at hh
    rw [hh,values,show a = some (j,i) from rfl,marker_some]
  obtain ⟨g,ha,h⟩ := L.factors _ L.mem univ (R.read a) (R.analytic a _)
  have ht : ∀ᶠ u in 𝓝 x, g (L.coord (f u)) = jInvariant (Translates.shift (t u) i) :=
    ((V.continuous_hodgePeriodMap hg (base p hp).smooth).tendsto x |>.eventually h).mono
      fun u hu => (hu (mem_univ _)).trans (he u)
  refine ⟨b ∘ g,hb.comp_of_eq ha ht.self_of_nhds,?_⟩
  filter_upwards [ht,(hc.tendsto x).eventually hi] with u hu hv
  exact (congrArg b hu).trans hv

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
