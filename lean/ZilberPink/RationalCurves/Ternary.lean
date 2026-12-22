import ZilberPink.RationalCurves.Neat
import ZilberPink.SpinLiftCriterion
import ZilberPink.RationalCurves.RankTwo
import ZilberPink.SurjectiveOptima

/-!
# Elliptic lifts of moving ternary variations on a punctured line

In split integral coordinates the highest Hodge line is a point of
the standard conic. Local square roots give oriented periods. The
ternary variation is locally represented on the trace-zero part of
the elliptic endomorphism variation.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function AffineLine Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {V : Variation (model P) 3}

private def orient {J : Square 2 ℤ} (h : reversal J) : RationalChange 3 where
  l := cx (act J)
  v := cx (act J)
  lv := h.twice
  vl := h.twice
  l_rat i j := ⟨act J i j,by simp [cx]⟩
  v_rat i j := ⟨act J i j,by simp [cx]⟩

private theorem orient_split {J : Square 2 ℤ} (h : reversal J)
    {Q : Square 3 ℚ} (hq : SplitForm Q) : SplitForm ((orient h).pushPairing Q) := by
  obtain ⟨c,hc,he⟩ := hq
  refine ⟨c,hc,fun v => ?_⟩
  rw [RationalChange.pairing_pushPairing,he]
  change c * quad ((cx (act J)).mulVec v) = _
  rcases h with rfl|rfl
  · rw [act_one,cx_one,one_mulVec]
  rw [flip_vec]; simp [quad]

private theorem top_axis {a : Fin 3 → ℤ} {B : Mat 3} (hs : Shape a)
    {v : Vec 2} (hv : Upper v) (hb : sq v ∈ step a B 1) : axis (slope v) ∈ piece a B 1 := by
  have he : (v 1 ^ 2)⁻¹ • sq v = axis (slope v) := by
    funext i
    fin_cases i <;> simp [axis,sq,slope] <;> field_simp [hv.ne]
  obtain ⟨u,hu,he'⟩ := (stepSpace a B 1).smul_mem (v 1 ^ 2)⁻¹ hb
  exact ⟨u,fun k hk => hu k (fun h => hk (le_antisymm (hs.hi k) h)),he'.trans he⟩

/-- The marked lattice is integral and the polarization is split in
its coordinates. No arithmetic condition on the punctures is used. -/
theorem charts_of_split_lattice {z : Space P} (hw : V.weight = 0) (hp : 0 < V.data.p (whole (Space P)))
    (D : V.ReferenceLattice z) (hD : SplitForm (D.e.pushPairing D.Q)) :
    ∃ U : UpperCharts (model P), U.variation.LocalHodgeRepresentation V := by
  let W := D.variation (smooth P)
  have hq (i) : W.Q i = D.e.pushPairing D.Q := rfl
  have hw' : W.weight = 0 := hw
  have hb (i x) (hi : x ∈ W.patch i) : Polarized 0 W.label (W.Q i) (W.H i x) :=
    hw' ▸ W.polarized i x hi
  have hs : Shape W.label :=
    shape_of_adjacent (hb z z (W.covers z)) (V.adjacent_of_positive_period hp)
  obtain ⟨L,j,hj,hL⟩ := exists_roots_high hD hq
  have hj' : W.label j = 1 := by have := hs.hi j;omega
  rw [hj'] at hL
  refine ⟨L.atlas,?_⟩
  have h : L.atlas.variation.endomorphisms.LocalTensorSubquotient W := by
    intro i
    let e := orient (L.sign i)
    have he : SplitForm (e.pushPairing (W.Q i)) := by rw [hq];exact orient_split (L.sign i) hD
    refine ⟨i,i,2*2,TensorExpr.standard,embedding e,?_⟩
    refine ((L.openPatch i i (L.covers i)).and (hL i)).mono fun x hx => ?_
    have hx' := L.subset _ hx.1
    refine ⟨hx.1,hx',fun t ht => ?_⟩
    rw [hw']
    exact he.intertwines (hb i x hx') hs (L.upper i x hx.1) (top_axis hs (L.upper i x hx.1) hx.2) ht
  exact L.atlas.variation.representation_endomorphisms.trans
    (h.representation.trans (D.localQuotients (smooth P)).2.representation)

end
end ZilberPink.Fuchsian.SpinSquare

/-!
# Lists represented by elliptic variations

Replacing a stationary summand by a frozen moving fiber preserves
the needed finiteness test. The fixed summands need no elliptic
presentation and the represented systems can have any common weight.
-/

namespace ZilberPink.Legendre.ModularDescent

open Coordinates AffineLine WeightedVariation Factors Set
noncomputable section
variable {P : Finset ℂ} {w : ℤ}

theorem represented_moving_line (L : List (WeightedVariation (model P) w))
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole (Space P)) →
      ∃ U : UpperCharts (model P), U.variation.LocalHodgeRepresentation T.V) :
    Variation.PullbackZilberPink (A:=LineProduct.base P) (sum L).V := by
  let S := LineProduct.base P
  apply finite_with_stationary (S:=S) L
  intro K hK x
  choose U hU using fun i : Fin K.length => h _ (hK _ (K.get_mem i)).1 (hK _ (K.get_mem i)).2
  let C := List.ofFn (fun i => elliptic (U i))
  have hv : (sum C).V.LocalHodgeRepresentation (sum K).V := by
    apply representation_sum
    intro T hT
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hT
    have hi : elliptic (U i) ∈ C := List.mem_ofFn.mpr ⟨i,rfl⟩
    exact (quotient_of_mem hi).representation.trans (hU i)
  let F := (sum C).freeze x :: C
  have hf : (sum F).V.FiniteOptima := by
    apply (Variation.pullbackZilberPink_iff (A:=S) _).mp
    apply rank_two_line F
    intro T hT hp
    rcases List.mem_cons.mp hT with rfl | hT
    · rw [ShortPower.period_freeze (A:=S)] at hp
      exact (lt_irrefl _ hp).elim
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hT
    exact le_refl 2
  exact (representation_plus (representation_freeze (U:=sum C) (U':=sum K) hv x) hv).finiteOptima (smooth P) hf

end
end ZilberPink.Legendre.ModularDescent

namespace ZilberPink.Fuchsian.SpinSquare

open Coordinates WeightedVariation Set Function
noncomputable section

variable {S : ModelObj}

/-- A split ternary reference lattice in a rank-three variation.
The lattice must be invariant under the full monodromy group. -/
def SplitTernary (T : WeightedVariation S.M 0) : Prop :=
  ∃ (V : Variation S.M 3) (hw : V.weight = 0), T = ⟨3,V,hw⟩ ∧
    ∃ (z : S.X) (D : V.ReferenceLattice z), SplitForm (D.e.pushPairing D.Q)

end
end ZilberPink.Fuchsian.SpinSquare

/-!
# Pulling back an invariant lattice from any reference point

The polarization is transported with the lattice. It need not
be the pairing of the original variation in the reference fiber.
-/

namespace ZilberPink.Coordinates.Variation.ReferenceLattice

open Matrix (mulVec_mulVec)
noncomputable section

variable {S B : ModelObj} {r : ℕ} {V : Variation S.M r} {z : S.X}

theorem exists_rebase (D : V.ReferenceLattice z) (x : S.X) :
    ∃ E : V.ReferenceLattice x, E.e.pushPairing E.Q = D.e.pushPairing D.Q := by
  let a := V.referenceTransport z x
  let Q := a⁻¹.pushPairing D.Q
  have hQ (v u : Vec r) : pairing Q v u = pairing D.Q (a.l.mulVec v) (a.l.mulVec u) :=
    a⁻¹.pairing_pushPairing D.Q v u
  have ha (g : RationalChange r) (hg : g ∈ V.monodromyGroup x) : a*g*a⁻¹ ∈ V.monodromyGroup z := by
    obtain ⟨γ,rfl⟩ := hg
    exact V.reference_loop z γ
  let E : V.ReferenceLattice x := {
    e := D.e * a, Q := Q
    integral := fun g hg => by
      simpa only [mul_inv_rev,mul_assoc] using D.integral _ (ha g hg)
    isometry := fun g hg v u => by
      have h (t : Vec r) : (a*g*a⁻¹).l.mulVec (a.l.mulVec t) = a.l.mulVec (g.l.mulVec t) := by
        rw [mulVec_mulVec,←RationalChange.mul_l,inv_mul_cancel_right,RationalChange.mul_l,mulVec_mulVec]
      rw [hQ,hQ,←h v,←h u]
      exact D.isometry _ (ha g hg) _ _
    polarized := fun {y} γ => by
      obtain ⟨η,hη⟩ := V.exists_referenceTransport z x
      have hp := a⁻¹.polarized_pushPairing (D.polarized (γ.trans η))
      change Polarized V.weight V.label Q (a.v * ((V.transportChange (γ.trans η)).l * V.H y y)) at hp
      rw [V.transportChange_trans_mul,show V.transportChange η = a from hη,
        RationalChange.mul_l,←mul_assoc,←mul_assoc,a.vl,one_mul] at hp
      exact hp }
  refine ⟨E,(D.e*a).pushPairing_eq ?_⟩
  intro v u
  rw [RationalChange.mul_l,←mulVec_mulVec,←mulVec_mulVec,D.e.pushPairing_isometry,hQ]

theorem exists_pullback {f : B.X → S.X} (D : V.ReferenceLattice z)
    (hf : B.M.RegularInCharts S.M f) (x : B.X) :
    ∃ E : (V.pullback hf).ReferenceLattice x, E.e.pushPairing E.Q = D.e.pushPairing D.Q := by
  obtain ⟨A,hA⟩ := D.exists_rebase (S:=S) (f x)
  let E : (V.pullback hf).ReferenceLattice x := {
    e := A.e, Q := A.Q
    integral := fun g hg => A.integral g (V.pullback_monodromyGroup_le hf x hg)
    isometry := fun g hg => A.isometry g (V.pullback_monodromyGroup_le hf x hg)
    polarized := fun γ => by
      rw [V.pullback_transportedFrame hf γ]
      exact A.polarized (hf.onPath γ) }
  exact ⟨E,hA⟩

end
end ZilberPink.Coordinates.Variation.ReferenceLattice

namespace ZilberPink.Fuchsian.SpinSquare

open Coordinates
variable {S B : ModelObj} {T : WeightedVariation S.M 0} {f : B.X → S.X}

theorem SplitTernary.pullback (h : SplitTernary (S:=S) T)
    (hf : B.M.RegularInCharts S.M f) :
    SplitTernary (S:=B) (WeightedVariation.pullback hf T) := by
  obtain ⟨V,hw,rfl,z,D,hD⟩ := h
  let x := Classical.arbitrary B.X
  obtain ⟨E,hE⟩ := D.exists_pullback (S:=S) (B:=B) hf x
  exact ⟨V.pullback hf,hw,rfl,x,E,hE.symm ▸ hD⟩

end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Fuchsian.SpinSquare

open Coordinates AffineLine WeightedVariation Set
noncomputable section
variable {P : Finset ℂ} {S : ModelObj}

/-- The split reference lattice need not be the original integral one. -/
theorem split_ternary_line (L : List (WeightedVariation (model P) 0))
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole (Space P)) → SplitTernary (S:=LineProduct.base P) T) :
    Variation.PullbackZilberPink (A:=LineProduct.base P) (sum L).V := by
  apply Legendre.ModularDescent.represented_moving_line L
  intro T hT hp
  obtain ⟨V,hw,rfl,z,D,hD⟩ := h T hT hp
  exact charts_of_split_lattice hw hp D hD

/-- A generator test without a hypothesis on the polarization. -/
theorem split_of_unipotent_generators {T : WeightedVariation S.M 0}
    (hr : T.r = 3) (hp : 0 < T.V.data.p (whole S.X)) (z : S.X)
    (G : Set (RationalChange T.r)) (hg : Subgroup.closure G = T.V.monodromyGroup z)
    (hu : ∀ g ∈ G, IsNilpotent (g.l - 1)) : SplitTernary (S:=S) T := by
  obtain ⟨r,V,hw⟩ := T
  change r = 3 at hr
  subst r
  obtain ⟨D,hD⟩ := split_lattice_of_unipotents (B:=S) hp hg
    (fun g h => projective_of_unipotent (hu g h))
  exact ⟨V,hw,rfl,z,D,hD⟩

/-- A split lattice restricts along an arbitrary regular map.
Neatness gives unipotent generators on the punctured line. -/
theorem ternary_on_line {f : Space P → S.X} (hf : (model P).RegularInCharts S.M f)
    (L : List (WeightedVariation S.M 0)) (z : S.X)
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole S.X) → SplitTernary (S:=S) T ∨
      (T.r = 3 ∧ NeatLevel (T.V.monodromyGroup z))) :
    ((sum L).V.pullback hf).FiniteOptima := by
  let B := LineProduct.base P
  change (WeightedVariation.pullback hf (sum L)).V.FiniteOptima
  rw [pullback_sum]
  apply (Variation.pullbackZilberPink_iff (A:=B) _).mp
  apply split_ternary_line
  intro U hU hu
  obtain ⟨T,hT,rfl⟩ := List.mem_map.mp hU
  have ht : 0 < T.V.data.p (whole S.X) := by
    change 0 < (T.V.pullback hf).data.p (whole (Space P)) at hu
    rw [T.V.pullback_period hf S.smooth] at hu
    exact hu.trans_le (T.V.period_mono (le_whole _))
  rcases h T hT ht with he|⟨hr,hg⟩
  · exact he.pullback (B:=B) hf
  let x := Classical.arbitrary (Space P)
  obtain ⟨G,hG,hn⟩ := unipotentGenerators_of_neat _ x (hg.pullback hf x)
  exact split_of_unipotent_generators (S:=B) hr hu x G hG hn

/-- Different moving summands may use different tests. A given
split lattice restricts to every line. A neat system of rank
three has a split lattice on each line where it still moves. -/
theorem ternary_period_curve {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {φ : (AffinePrincipal.obj p hp).X → S.X}
    (hφ : (AffinePrincipal.obj p hp).M.RegularInCharts S.M φ) (hs : DenseRange φ)
    (L : List (WeightedVariation S.M 0)) (z : S.X)
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole S.X) → SplitTernary (S:=S) T ∨
      (T.r = 3 ∧ NeatLevel (T.V.monodromyGroup z)))
    (hd : (sum L).V.data.p (whole S.X) ≤ 1) :
    Variation.PullbackZilberPink (A:=S) (sum L).V :=
  (sum L).V.finite_of_period_lines hφ hs hd (fun _ _ hf _ => ternary_on_line hf L z h)

theorem split_ternary_of_surjective_line {f : Space P → S.X} (hf : (model P).RegularInCharts S.M f)
    (hs : Function.Surjective f) (L : List (WeightedVariation S.M 0))
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole S.X) → SplitTernary (S:=S) T) :
    Variation.PullbackZilberPink (A:=S) (sum L).V :=
  (Variation.pullbackZilberPink_iff (A:=S) _).mpr
    (((sum L).V.finiteOptima_iff_surjective (A:=S) (B:=LineProduct.base P) hf hs).mpr
      (ternary_on_line hf L (Classical.arbitrary S.X) (fun T hT hp => .inl (h T hT hp))))

end
end ZilberPink.Fuchsian.SpinSquare

namespace ZilberPink.Coordinates.PairProjector

open WeightedVariation AffinePrincipal Fuchsian.SpinSquare

variable (p : PrimeChart.Pol 1) (hp : p ≠ 0) (L : List (WeightedVariation (obj p hp).M 0))

/-- The conclusion of the one-dimensional complex estimate holds for
arbitrarily long lists with split ternary moving factors. -/
theorem split_ternary_principal
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole (obj p hp).X) → SplitTernary (S:=obj p hp) T)
    (Y : Subvariety (obj p hp).X) :
    Bound (B:=obj p hp) L Y (PointExcess.drops False (sum L).V Y 1) := by
  have hv := split_ternary_of_surjective_line (S:=obj p hp) (regular_unpunctured p hp)
    (surjective_unpunctured p hp) L h
  exact of_finite ((sum L).V.pullbackZilberPink_iff.mp hv) Y

/-- Direct specialization of the target bound to rank-three
factors with unipotent generators. No restriction on the length,
irreducibility or generic orbit dimension is necessary here. -/
theorem unipotent_ternary_principal (z : (obj p hp).X)
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole (obj p hp).X) →
      T.r = 3 ∧ ∃ G : Set (RationalChange T.r), Subgroup.closure G = T.V.monodromyGroup z ∧
        ∀ g ∈ G, IsNilpotent (g.l - 1)) :
    Bound (B:=obj p hp) L (whole (obj p hp).X)
      (PointExcess.drops False (sum L).V (whole (obj p hp).X) 1) := by
  apply split_ternary_principal
  intro T hT hpos
  obtain ⟨hr,G,hg,hu⟩ := h T hT hpos
  exact split_of_unipotent_generators hr hpos z G hg hu

/-- At a neat level, no hypothesis on the generators is required. -/
theorem neat_ternary_principal (z : (obj p hp).X)
    (h : ∀ T ∈ L, 0 < T.V.data.p (whole (obj p hp).X) →
      T.r = 3 ∧ NeatLevel (T.V.monodromyGroup z)) :
    Bound (B:=obj p hp) L (whole (obj p hp).X)
      (PointExcess.drops False (sum L).V (whole (obj p hp).X) 1) := by
  apply unipotent_ternary_principal p hp L z
  intro T hT hpos
  obtain ⟨hr,hn⟩ := h T hT hpos
  exact ⟨hr,AffinePrincipal.unipotentGenerators_of_neat T.V z hn⟩

end ZilberPink.Coordinates.PairProjector
