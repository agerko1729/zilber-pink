import ZilberPink.EllipticFactorFlags
import ZilberPink.EllipticFactorExternal
import ZilberPink.PeriodDomain

/-!
# The period dimension in independent elliptic coordinates
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine ProjectiveModel
noncomputable section

variable {I : Type} {S D : ModelObj} {u : S.X → I → ℂ}
    {g : S.X → D.X} {W : WeightedVariation S.M 1}

theorem Separates.period_bound (h : Separates W u) (hg : S.M.RegularInCharts D.M g)
    (hi : Function.Injective (fun x => (g x,u x))) (Y : Subvariety S.X) :
    sdim Y ≤ sdim (whole D.X) + W.V.data.p Y := by
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  obtain ⟨L⟩ := S.smooth.2.exists_local_plot x
  obtain ⟨A⟩ := D.smooth.2.exists_local_plot (g x)
  obtain ⟨H,hH,he⟩ := W.V.exists_flag_coordinates_iff L (W.V.covers x)
  let Q := A.q ∘ D.M.chart A.j ∘ g
  have hQ : S.M.GermAnalytic Q x := by
    apply GermAnalytic.of_plot L
    have ha : D.M.GermAnalytic (A.q ∘ D.M.chart A.j) ((g ∘ L.g) 0) := by
      rw [Function.comp_apply,L.center]
      exact A.germAnalytic_parameters
    exact ha.plot (hg.preservesPlots L.plot)
  have hq : S.M.Near x (fun y => y ∈ (Y : Set S.X) → H y = H x → Q y = Q x → y = x) := by
    refine ((h x).and (he.and (hg.preimage_near A.recovers))).mono fun y hy _ h₁ h₂ => ?_
    have hr : A.g (Q y) = g y := (hy.2.2 (mem_univ _)).2
    rw [h₂,show Q x = 0 from A.origin,A.center] at hr
    exact hi (Prod.ext hr.symm (hy.1 (hy.2.1.1.mp h₁)))
  obtain ⟨y,B,⟨hy,he'⟩,hr⟩ := exists_full_rank_on hx hH hQ hq ((W.V.openPatch x x (W.V.covers x)).and he)
  have hb := B.center.symm ▸ hy
  obtain ⟨C,hc⟩ := W.V.transversality x _ B.g B.plot (B.plot.eventually_of_near (W.V.openPatch _ _ hb))
  rw [he'.2 _ _ _ B.center B.plot hc] at hr
  have hl := W.V.flagRank_le_period B.plot B.lands hb hc
  unfold sdim
  omega

theorem Separates.power_period_bound (D B : ModelObj) {W : WeightedVariation B.M 1}
    {u : B.X → I → ℂ} (h : Separates W u) (hi : Function.Injective u)
    (k : ℕ) (Y : Subvariety (D.power B k).X) :
    sdim Y ≤ sdim (whole D.X) + (D.joint B W k).V.data.p Y := by
  apply (h.power D B k).period_bound (D.param_regular B k) _ Y
  intro x y he
  obtain ⟨hp,hv⟩ := Prod.mk.inj he
  exact D.power_ext B hp (fun i => hi (funext (fun j => congrFun hv (i,j))))

theorem Separates.power_period_eq_dim (D B : ModelObj) {W : WeightedVariation B.M 1}
    {u : B.X → I → ℂ} (h : Separates W u) (hi : Function.Injective u)
    (hd : sdim (whole D.X) = 0) (k : ℕ) (Y : Subvariety (D.power B k).X) :
    (D.joint B W k).V.data.p Y = sdim Y := by
  refine le_antisymm ((D.joint B W k).V.period_le_sdim Y) ?_
  simpa only [hd,zero_add] using h.power_period_bound D B hi k Y

variable [Finite I] (D B : ModelObj) (k : ℕ) {f : I → B.X → Space twice}
    (hf : ∀ i, B.M.RegularInCharts line.M (f i)) (hi : Function.Injective (values f))
    (hd : sdim (whole B.X) = Nat.card I)
    {V : WeightedVariation B.M 1} (P : Parameters V (values f)) (h : Separates V (values f))
include P h hi hf hd

theorem Parameters.power_period_of_special {Y : Subvariety (D.power B k).X}
    (hY : Y ∈ (D.joint B V k).V.data.special) :
    (D.joint B V k).V.data.p Y = (D.joint B V k).V.data.a Y := by
  have hu := (D.joint B V k).V.period_le_domain Y
  have hl := (h.power D B k).period_bound (D.param_regular B k) (external_injective D B k hi) Y
  have he := (P.power_special_iff_dimension D B k hf hi hd Y).mp hY
  omega

theorem Parameters.power_period :
    (D.joint B V k).V.data.p (whole (D.power B k).X) = Nat.card (Fin k × I) := by
  have ha := P.power_domain D B k hf hi hd
  have he := P.power_period_of_special D B k hf hi hd h (Y := whole _) (fun Z hlt _ => hlt.not_ge (le_whole Z))
  exact he.trans ha

end
end ZilberPink.Legendre.Factors
