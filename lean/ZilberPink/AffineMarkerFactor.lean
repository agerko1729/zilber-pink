import ZilberPink.AffineMarkerRecover
import ZilberPink.AAKVelocity

/-!
# A dominant algebraic period factorization with identity first map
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

theorem Reader.factor (R : Reader V hg) (hl : V.DomainLevel (base p hp).smooth z Γ) :
    ∃ F : V.AlgebraicPeriodFactor (base p hp).smooth hg (base p hp).M, F.f = id := by
  let N := model (cut p)
  let f := V.hodgePeriodMap hg (base p hp).smooth
  have hm (x : part (cut p)) : ∃ (k : ℕ) (L : EmbeddingChart (f (N.point x)) k)
      (g : Vec (d+1) → Vec k) (b : Vec k → Vec (d+1)),
      AnalyticAt ℂ g (N.chart 0 x) ∧ AnalyticAt ℂ b (L.coord (f (N.point x))) ∧
        ∀ᶠ t in 𝓝 (N.point x), g (N.chart 0 (N.value t)) = L.coord (f t) ∧
          b (L.coord (f t)) = N.chart 0 (N.value t) := by
    obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart (base p hp).smooth hg hl (f (N.point x))
    have ha : N.GermAnalytic (L.coord ∘ f ∘ N.point) x :=
      V.germAnalytic_of_domainHolomorphic (base p hp).smooth hg hl (L.holomorphic _ L.mem)
    obtain ⟨g,hg',he⟩ := ha.in_chart (nonzero (cut p) x)
    choose B hB h using R.recover (N.point x) L
    let b := fun u => (Fin.cons 1 (fun j => B j u) : Vec (d+1))
    refine ⟨k,L,g,b,hg',AnalyticAt.pi (Fin.cases analyticAt_const hB),?_⟩
    have ht : ∀ᶠ t in 𝓝 (N.point x), L.coord (f t) = g (N.chart 0 (N.value t)) :=
      (N.eventually_point_iff _ _).mpr he
    filter_upwards [ht,eventually_all.mpr h] with t ht' hw
    refine ⟨ht'.symm,funext (Fin.cases ?_ (fun i => hw i))⟩
    exact (div_self (nonzero (cut p) (N.value t))).symm
  let F : V.AlgebraicPeriodFactor (base p hp).smooth hg (base p hp).M := {
    f := id
    regular := (base p hp).M.regular_id
    embed := f
    closed := R.closed hl
    eq_map := fun _ => rfl
    germs := fun x => by
      obtain ⟨k,L,g,b,ha,hb,h⟩ := hm x
      exact ⟨(0 : Fin (d+1)),k,L,g,b,nonzero (cut p) x,ha,hb,h⟩ }
  exact ⟨F,rfl⟩

end Markers

end AffinePrincipal
end
end ZilberPink.Coordinates
