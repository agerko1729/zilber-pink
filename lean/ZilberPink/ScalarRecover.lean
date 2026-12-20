import ZilberPink.ScalarReader

/-!
# Holomorphic recovery of every coordinate on the chosen chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ScalarChart

open MvPolynomial
variable {A : ModelObj} (F : ScalarChart A)

open Legendre.NeatMarker
variable (v : Index A → ℂ) [IrreducibleSpace (F.source v)]

open DomainQuotient
variable {F v} {r : ℕ} {V : Variation (F.base v).M r} {z : (F.base v).X}
  {Γ : Subgroup (RationalChange r)} {hg : V.monodromyGroup z ≤ Γ}

theorem Reader.recover (R : Reader V hg) (hv : Injective v) (x : (F.base v).M.Points) {k : ℕ}
    (L : EmbeddingChart (V.hodgePeriodMap hg (F.base v).smooth x) k) (j : Fin A.n) :
    ∃ b : Vec k → ℂ, AnalyticAt ℂ b (L.coord (V.hodgePeriodMap hg (F.base v).smooth x)) ∧
      ∀ᶠ u in 𝓝 x, b (L.coord (V.hodgePeriodMap hg (F.base v).smooth u)) =
        (F.base v).M.chart F.j ((F.base v).M.value u) j := by
  let f := V.hodgePeriodMap hg (F.base v).smooth
  let t := F.t v j.succ ∘ (F.base v).M.value
  have hc : Continuous t := F.continuous_t v j.succ
  have hh (i) : t x+v (j.succ,i) ∈ valid := (F.input v x (j.succ,i)).property
  obtain ⟨i,b,hb,hi⟩ := Legendre.NeatMarker.inverse (row v hv _) hh
  let a := (j.succ,i)
  have he (u) : R.read a (f u) = J (t u + v a) := R.eval a ((F.base v).M.value u)
  obtain ⟨g,ha,h⟩ := L.factors _ L.mem univ (R.read a) (R.analytic a _)
  have ht : ∀ᶠ u in 𝓝 x, g (L.coord (f u)) = J (t u + v a) :=
    ((V.continuous_hodgePeriodMap hg (F.base v).smooth).tendsto x |>.eventually h).mono
      fun u hu => (hu (mem_univ _)).trans (he u)
  refine ⟨b ∘ g,hb.comp_of_eq ha ht.self_of_nhds,?_⟩
  filter_upwards [ht,(hc.tendsto x).eventually hi] with u hu hu'
  exact (congrArg b hu).trans hu'

end ScalarChart
end
end ZilberPink.Coordinates
