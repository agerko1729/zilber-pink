import ZilberPink.ScalarRecover
import ZilberPink.AAKVelocity

/-!
# An algebraic period image at the chosen level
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

theorem Reader.factor (R : Reader V hg) (hv : Injective v) (hl : V.DomainLevel (F.base v).smooth z Γ) :
    ∃ H : V.AlgebraicPeriodFactor (F.base v).smooth hg (F.base v).M, H.f = id := by
  let N := (F.base v).M
  let f := V.hodgePeriodMap hg (F.base v).smooth
  let H : V.AlgebraicPeriodFactor (F.base v).smooth hg (F.base v).M := {
    f := id
    regular := N.regular_id
    embed := f
    closed := R.closed hv hl
    eq_map := fun _ => rfl
    germs := fun x => by
      obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart (F.base v).smooth hg hl (f (N.point x))
      have ha : N.GermAnalytic (L.coord ∘ f ∘ N.point) x :=
        V.germAnalytic_of_domainHolomorphic (F.base v).smooth hg hl (L.holomorphic _ L.mem)
      obtain ⟨g,hg',he⟩ := ha.in_chart (F.chart_ne v x)
      choose B hB h using R.recover hv (N.point x) L
      refine ⟨F.j,k,L,g,fun u i => B i u,F.chart_ne v x,hg',AnalyticAt.pi hB,?_⟩
      have ht : ∀ᶠ t in 𝓝 (N.point x), L.coord (f t) = g (N.chart F.j (N.value t)) :=
        (N.eventually_point_iff _ _).mpr he
      filter_upwards [ht,eventually_all.mpr h] with t ht' hw
      exact ⟨ht'.symm,funext hw⟩ }
  exact ⟨H,rfl⟩

end ScalarChart
end
end ZilberPink.Coordinates
