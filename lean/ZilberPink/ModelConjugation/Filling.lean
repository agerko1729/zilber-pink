import ZilberPink.BKUFillingSources
import ZilberPink.Geometric.Factors
import ZilberPink.ModelConjugation.Directions
import ZilberPink.ModelConjugation.Flags
import ZilberPink.ModelConjugation.Propagation
import ZilberPink.ModelConjugation.Returns
import ZilberPink.ModelConjugation.Submersion

/-!
# Conjugation for variations filling their Hodge domain

At a submersive point of orbit dimension zero, a dominant return
correspondence has a parametrized transverse slice. Conjugation
retains dominance, moving dimension and transverse limiting
directions. At a second submersive point the flag velocities in
these directions leave no room for a diagonal orbit direction.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Filter
open scoped Topology
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem submersive_zero (hm : V.restrictedMonodromyRank (whole B.X) = V.data.a (whole B.X)) :
    ∃ S : Finset ℂ, ∀ σ, Fix σ S → ∀ (A : Action B σ) x,
      V.SubmersivePeriodAt x → V.SubmersivePeriodAt (A.e x) →
      V.pointOrbitRank x = 0 → V.pointOrbitRank (A.e x) = 0 := by
  let C := B.product B
  let W : Variation C.M (r+r) := V.productSum V rfl
  obtain ⟨S,hS⟩ := parameters_square V hm
  obtain ⟨R,hR⟩ := Secants.transport C
  refine ⟨S ∪ R,fun σ hσ A x hx hy hz => ?_⟩
  obtain ⟨d,L,F,hF,hfr⟩ := hy
  have hd : sdim (whole B.X) = (d : ℤ) :=
    congrArg (fun n : ℕ => (n:ℤ)) (B.M.immersedPlot_dimension L).symm
  obtain ⟨Y,j,g,hr,hf,hg,hj,h₀,hplot,hY,hi⟩ := V.exists_submersive_return hx hz hd
  obtain ⟨D,hpair,hD⟩ := hS σ (hσ.mono Finset.subset_union_left) A
  have he := hpair x x
  have hu : W.data.a (D.var Y) ≤ (flagRank V.label F : ℤ) :=
    ((hD Y hf hg).2.2.trans_le hr).trans_eq hfr.symm
  obtain ⟨P,hP,hpt,hpc⟩ := Secants.transverse D hj he (fun v h => by
    rw [←he]
    exact hR σ (hσ.mono Finset.subset_union_right) D Y _ _ v h) hplot h₀ hY hi L W
  apply square_rank_zero V L F hF rfl P hP hpt
  intro v hv
  obtain ⟨G,hGr,hG,hr,hv⟩ := hpc v hv
  exact ⟨G,hGr,hG,hr.trans hu,hv⟩

/-- A single finitely generated coefficient field suffices for the full
orbit dimension on every subvariety, including in the critical locus. -/
theorem invariant_filling (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    DomainInvariant (B := B) V := by
  have hm : V.restrictedMonodromyRank (whole B.X) = V.data.a (whole B.X) := by
    have hh := V.restrictedMonodromyRank_bounds (whole B.X)
    omega
  obtain ⟨U,hu,hn,hs⟩ := V.exists_open_submersive h
  exact invariant_of_submersive_zero V hu hn hs hm (submersive_zero V hm)

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Pullbacks of variations of full period dimension

Each summand may come from a different smooth base. The period
maps on the common source can be correlated or constant.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open WeightedVariation
open private empty_orbit from ZilberPink.Geometric.Factors
open private FillingSource.full_product from ZilberPink.BKUFillingSources
noncomputable section
variable {A B : ModelObj} {w : ℤ} {U T : WeightedVariation B.M w}

/-- A regular pullback of a variation whose period dimension
equals the dimension of its generic Hodge domain. -/
def RegularSource (U : WeightedVariation B.M w) : Prop :=
  ∃ (A : ModelObj) (V : WeightedVariation A.M w), V.V.data.a (whole A.X) ≤ V.V.data.p (whole A.X) ∧
    ∃ (f : B.X → A.X) (hf : B.M.RegularInCharts A.M f), U = pullback hf V

theorem RegularSource.self (U : WeightedVariation B.M w)
    (hu : U.V.data.a (whole B.X) ≤ U.V.data.p (whole B.X)) : RegularSource (B := B) U :=
  ⟨B,U,hu,id,B.M.regular_id,rfl⟩

theorem RegularSource.small (U : WeightedVariation B.M w) (ha : U.V.data.a (whole B.X) ≤ 1)
    (hp : 0 < U.V.data.p (whole B.X)) : RegularSource (B := B) U :=
  RegularSource.self U (by omega)

theorem RegularSource.invariant (h : RegularSource (B := B) U) : DomainInvariant (B := B) U.V := by
  obtain ⟨C,V,hv,f,hf,rfl⟩ := h
  exact (invariant_filling V.V hv).pullback hf

theorem RegularSource.pullback (h : RegularSource (B := B) U) {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) : RegularSource (B := A) (WeightedVariation.pullback hf U) := by
  obtain ⟨C,V,hv,g,hg,rfl⟩ := h
  exact ⟨C,V,hv,g ∘ f,hg.comp hf,rfl⟩

theorem RegularSource.freeze (h : RegularSource (B := B) U) (x : B.X) : RegularSource (B := B) (U.freeze x) :=
  h.pullback (B.M.regular_const B.M x)

theorem RegularSource.plus (h : RegularSource (B := B) U) (h' : RegularSource (B := B) T) :
    RegularSource (B := B) (U.plus T) := by
  obtain ⟨C,V,hv,f,hf,rfl⟩ := h
  obtain ⟨D,W,hw,g,hg,rfl⟩ := h'
  let b := V.weight.trans W.weight.symm
  let J : WeightedVariation (D.product C).M w := ⟨V.r+W.r,W.V.productSum V.V b,V.weight⟩
  exact ⟨D.product C,J,FillingSource.full_product W V hw hv,fun x => ⟨g x,f x⟩,hg.segreMk hf,rfl⟩

theorem regularSource_sum (L : List (WeightedVariation B.M w)) (h : ∀ U ∈ L, RegularSource (B := B) U) :
    RegularSource (B := B) (sum L) := by
  induction L with
  | nil =>
    apply RegularSource.self (empty B.M w)
    rw [empty_orbit]
    exact Int.natCast_nonneg _
  | cons U L ih =>
    exact (h U (List.mem_cons_self ..)).plus (ih fun V hv => h V (List.mem_cons_of_mem _ hv))

end
end ZilberPink.Coordinates.ModelConjugation
