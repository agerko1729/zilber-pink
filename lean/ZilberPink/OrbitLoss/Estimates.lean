import ZilberPink.OrbitLoss.Defect
import ZilberPink.OrbitLoss.High
import ZilberPink.OrbitLoss.Selection

/-!
# A point test with neat, rationally simple moving factors

Pass to a finite cover of a dense open before decomposing a full
system. The cover preserves dimension and monodromy Lie algebras.
The base of the resulting point test can be any smooth model. In
particular, the cover need not be rational.
-/

namespace ZilberPink.Coordinates

open Set WeightedVariation IrreducibleFactors
noncomputable section

/-- A local representation preserving orbit dimensions on every input
also preserves period dimensions there. -/
theorem SpinSweep.Preserves.period {B : ModelObj} {w u : ℤ} {U : WeightedVariation B.M w}
    {V : WeightedVariation B.M u} (h : SpinSweep.Preserves (B := B) U V) (Y : Subvariety B.X) :
    U.V.data.p Y = V.V.data.p Y := by
  have hp := h.represents.period_le B.smooth Y
  have hd := h.represents.period_defect_le (B := B) Y
  unfold Data.δ at hd
  rw [h.orbit Y] at hd
  omega

namespace BKU

/-- Equivalent open problem. The joint period dimension is maximal.
The point bound is only required on a nonempty Zariski open, without
a properness or arithmetic hypothesis on the systems being tested. -/
theorem conjecture_iff_neat_factors :
    Conjecture ↔ ∀ (B : ModelObj) (z : B.X) (K : List (WeightedVariation B.M 0)),
      0 < sdim (whole B.X) → (∀ T ∈ K, NeatFactor (B := B) z T) →
      (sum K).V.data.p (whole B.X) = sdim (whole B.X) → (sum K).V.OpenPointBound := by
  rw [conjecture_iff_analytic]
  constructor
  · intro h B _ K _ _ _
    let V := (sum K).V
    have hz := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp h)
    have hf := (zilberPink_iff_numerical_nondensity.mp hz).finiteOptima B V
    exact (Variation.openOrbitBound_of_numerical_nondense B.smooth
      (V.numerical_nondense_of_finiteOptima hf)).points
  intro h
  apply (PointExcess.analyticZilberPink_iff (PointExcess.smallOnRays_const 0)).mpr
  intro d p hp B W hm hr hd he hD
  obtain ⟨z, hfull, hsize, _⟩ := hm
  obtain ⟨P, C, f, hf, _, _, _, hden, hdim, hlev⟩ := W.V.exists_finite_open_connectedLevel (B := B) 4
  let g := P.regular.comp hf
  let U := WeightedVariation.pullback g W
  let x := Classical.arbitrary C.X
  have hn : NeatLevel (U.V.monodromyGroup x) :=
    neatLevel_of_principal (.inr rfl) fun e he' =>
      ((U.V.mem_connectedPrincipalGroup C.smooth x 4 e).mp (hlev x he')).2.2
  have hF : U.V.FullMonodromyLie C.smooth x :=
    (W.V.pullback_fullMonodromyLie_iff_of_dense (A := C) (B := B) g hden x).mpr (hfull.at_point _)
  have hR : U.V.monodromyDimension x = U.r := by
    change (W.V.pullback g).monodromyDimension x = W.r
    rw [Variation.monodromyDimension, W.V.pullback_monodromy_lie_of_dense (A := C) (B := B) g hden x]
    exact hsize _
  obtain ⟨K, hK, _, hU⟩ := neat_decompose (B := C) U hn hF hR (show 0 < W.r by omega)
  have hC : sdim (whole C.X) = d := hdim.trans (AffinePrincipal.dimension p hp)
  have hper : (sum K).V.data.p (whole C.X) = sdim (whole C.X) := by
    rw [← hU.period, hC]
    change (W.V.pullback g).data.p (whole C.X) = d
    rw [W.V.pullback_period g B.smooth, g.imageClosure_whole hden, he]
  have hpt := h C x K (by omega) hK hper
  obtain ⟨O, ho, ⟨y, hy⟩, hb⟩ :=
    (W.V.openPointBound_iff_pullback_of_dimension (A := C) (B := B) g hden hdim).mpr
      (hpt.orbit (fun Y => (hU.orbit Y).symm))
  obtain ⟨t, ht, _, _, hl⟩ := mem_closure_iff.mp (hD (mem_univ y)) O ho hy
  have ht' := hb t ht
  rw [Variation.source_defect_sdim] at hl
  unfold PointExcess.threshold at hl
  omega

end BKU
end
end ZilberPink.Coordinates

/-!
## Two open estimates for the proper-map conjecture

One tests strict drops on at most two systems of adjoint level
greater than two. The other tests excess drops on short lists of
level at most two. Neither estimate is assumed as an axiom.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Classical Set WeightedVariation IrreducibleFactors PairLoss PairProjector
noncomputable section

/-- Each test is over a smooth base of positive dimension. All slots
are neat moving factors, with additive generic orbit dimensions on
every sublist. A bound may depend on the base and on the list. -/
def SeparatedEstimate : Prop :=
  ∀ (B : ModelObj) (d : ℕ) (z : B.X) (H : Finset (WeightedVariation B.M 0)),
    0 < d → sdim (whole B.X) = d → (∀ U ∈ H, NeatFactor (B := B) z U) → Additive (B := B) H →
      (HighCase (B := B) H → Bound (B := B) H.toList (whole B.X) (firstDrops (B := B) H)) ∧
      (LowCase (B := B) z d H → Bound (B := B) H.toList (whole B.X) (minimalDrops (B := B) d H))

/-- Only Zariski non-density, with no explicit height or denominator.
The two exceptional sets use different thresholds. -/
def SeparatedNondensity : Prop :=
  ∀ (B : ModelObj) (d : ℕ) (z : B.X) (H : Finset (WeightedVariation B.M 0)),
    0 < d → sdim (whole B.X) = d → (∀ U ∈ H, NeatFactor (B := B) z U) → Additive (B := B) H →
      (HighCase (B := B) H → ¬ Dense (firstDrops (B := B) H)) ∧
      (LowCase (B := B) z d H → ¬ Dense (minimalDrops (B := B) d H))

private theorem estimates (h : BKU.Conjecture) : SeparatedEstimate := by
  have ha := BKU.conjecture_iff_analytic.mp h
  have hz := zilberPink_iff_moving_generic_bound.mpr (analyticZilberPink_iff_moving.mp ha)
  have hn := zilberPink_iff_numerical_nondensity.mp hz
  intro B d z H _ _ hf _
  constructor
  · intro hc
    have hh (U) (hu : U ∈ H.toList) : Higher (B := B) z U 2 := by
      have ht := hf U (Finset.mem_toList.mp hu)
      exact ⟨ht.full, ht.simple, hc.2.2.2 U (Finset.mem_toList.mp hu)⟩
    refine (high_list_bound (B := B) H.toList (fun U hu => (hh U hu).monodromy_above)
      (fun U _ V _ => hn.finiteOptima B (U.plus V).V _ (whole B.X).isClosed)).subset ?_
    intro x hx
    have ht := hx.1
    rw [score, loss, Variation.domain_point] at ht
    exact sub_pos.mp ht
  intro _
  exact (of_finite (hn.finiteOptima B (sum H.toList).V) _).subset (fun _ hx => hx.1.1)

private theorem nondensity (h : SeparatedEstimate) : SeparatedNondensity := by
  intro B d z H hd he hf ha
  obtain ⟨hu, hl⟩ := h B d z H hd he hf ha
  exact ⟨fun hc ht => (hu hc).nonDense (subset_univ _) (fun x _ => ht x),
    fun hc ht => (hl hc).nonDense (subset_univ _) (fun x _ => ht x)⟩

private theorem of_nondensity (h : SeparatedNondensity) : BKU.Conjecture := by
  apply BKU.conjecture_iff_neat_factors.mpr
  intro B z L hd hf _
  let d := (sdim (whole B.X)).toNat
  have he : sdim (whole B.X) = d := (Int.toNat_of_nonneg hd.le).symm
  have hd' : 0 < d := by omega
  let F := L.toFinset.powerset.filter (Additive (B := B))
  let E := fun (S : ↥F) => if HighCase (B := B) S.val then firstDrops (B := B) S.val
    else if LowCase (B := B) z d S.val then minimalDrops (B := B) d S.val else ∅
  have hn (S : ↥F) : ¬ Dense (E S) := by
    obtain ⟨hs, ha⟩ := Finset.mem_filter.mp S.property
    obtain ⟨hu, hl⟩ := h B d z S.val hd' he
      (fun U hh => hf U (List.mem_toFinset.mp (Finset.mem_powerset.mp hs hh))) ha
    unfold E
    split
    · exact hu ‹_›
    split
    · exact hl ‹_›
    intro h'
    simpa only [closure_empty, mem_empty_iff_false] using h' z
  let C := ⋃ S : ↥F, closure (E S)
  have hc : IsClosed C := isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hp : Cᶜ.Nonempty := by
    by_contra ht
    obtain ⟨S, hS⟩ := Cover.one_member (whole B.X).isIrreducible _ (fun _ => isClosed_closure)
      (show ∀ x ∈ (whole B.X : Set B.X), ∃ S, x ∈ closure (E S) from
        fun x _ => mem_iUnion.mp (show x ∈ C by by_contra h'; exact ht ⟨x, h'⟩))
    exact hn S (fun x => hS (mem_univ x))
  refine ⟨Cᶜ, hc.isOpen_compl, hp, fun x hx => ?_⟩
  by_contra! ht
  have hr : x ∈ PointExcess.drops False (sum L).V (whole B.X) 1 := by
    refine ⟨mem_univ _, False.elim, ?_⟩
    rw [Variation.source_defect_sdim]
    omega
  obtain ⟨H, hH, ha, hr⟩ := select_by_level hd' he L hf hr
  let S : ↥F := ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH, ha⟩⟩
  apply hx (mem_iUnion.mpr ⟨S, subset_closure (show x ∈ E S from ?_)⟩)
  rcases hr with ⟨hu, hx⟩ | ⟨hl, hx⟩
  · simpa only [E, S, if_pos hu] using hx
  have hu : ¬ HighCase (B := B) H := by
    rintro ⟨⟨U, hU⟩, _, _, ht'⟩
    exact ht' U hU (hl.2.2 U hU)
  simpa only [E, S, if_neg hu, if_pos hl] using hx

theorem conjecture_iff_nondensity : BKU.Conjecture ↔ SeparatedNondensity :=
  ⟨fun h => nondensity (estimates h), of_nondensity⟩

theorem conjecture_iff_estimate : BKU.Conjecture ↔ SeparatedEstimate :=
  ⟨estimates, fun h => of_nondensity (nondensity h)⟩

end
end ZilberPink.Coordinates.OrbitLoss
