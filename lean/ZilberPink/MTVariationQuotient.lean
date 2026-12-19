import ZilberPink.MTGenericProjection
import ZilberPink.MTSurjective
import ZilberPink.MTFiltration
import ZilberPink.MTProjectionRanks

/-!
# Orbit dimensions for rational Hodge quotients

In a local marking the quotient must be a fixed rational
matrix intertwining the Hodge tori throughout a neighborhood.
We recover the four ranks of a comparison in a single pair
of filtrations, including for singular subvarieties.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ} {B : Mat r} {C : Mat s}
  {P : MTQuotient r s} {G : Set (Mat r)}

theorem MTQuotient.Compatible.filtered_strict (h : P.Compatible w a B b C)
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hG : RationalGroup G)
    (hT : hodgeTorus w a B ⊆ G) (hr : ∀ A ∈ lie G, P.Respects A) :
    Filtered.Strict P.l (parabolicSpace a B) (parabolicSpace b C) (lieSpace hG) := by
  have he := h.strict_lie hB hC hG hT hr 0
  rw [endFiltration_zero, endFiltration_zero] at he
  exact SetLike.coe_injective he

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (W : Variation M s)

def ChartQuotient (i j : X) (P : MTQuotient r s) (y : X) : Prop :=
  y ∈ V.patch i ∧ y ∈ W.patch j ∧ P.Compatible V.weight V.label (V.H i y) W.label (W.H j y)

/-- A fixed Hodge quotient in each local marking. The local
quotients need not glue to a morphism on the entire base. -/
def LocalHodgeQuotient : Prop :=
  V.weight = W.weight ∧ ∀ x, ∃ i j P, M.Near x (V.ChartQuotient W i j P)

variable {V W} {x i j : X}

theorem ChartQuotient.projection (h : V.ChartQuotient W i j P x) (hw : V.weight = W.weight) :
    V.ChartProjection W i j P.l x := by
  obtain ⟨hi, hj, hc⟩ := h
  have hB := (V.polarized i x hi).basis
  have hC := (W.polarized j x hj).basis
  refine ⟨hi, hj, ?_, hc.filtered_strict hB hC (V.markedGroup_rational hi)
    (torus_le_pointGroup _ _ _) (fun _ hA => hc.respects_lie hB hA)⟩
  apply SetLike.coe_injective
  change P.l '' lie (pointGroup V.weight V.label (V.H i x)) = lie (pointGroup W.weight W.label (W.H j x))
  rw [← hw]
  exact hc.image_lie hB hC

variable [IrreducibleSpace X] {Y Z : Subvariety X}

theorem LocalHodgeQuotient.orbit_le (h : V.LocalHodgeQuotient W) (Y : Subvariety X) :
    W.data.a Y ≤ V.data.a Y := by
  obtain ⟨x, hx, he⟩ := (W.domain_isGreatest Y).1
  obtain ⟨i, j, P, hp⟩ := h.2 x
  have hk := (hp.self.projection h.1).increment hp.self.1
  have hn := Filtered.rank_nonneg (parabolicSpace V.label (V.H i x)) (V.chartLieSpace hp.self.1 ⊓ P.l.ker)
  have ha := (V.domain_isGreatest Y).2 ⟨x, hx, rfl⟩
  omega

theorem LocalHodgeQuotient.max_of_max (h : V.LocalHodgeQuotient W) (hs : M.Smooth)
    (hx : x ∈ (Y : Set X)) (hm : V.pointOrbitRank x = V.data.a Y) :
    W.pointOrbitRank x = W.data.a Y := by
  obtain ⟨i, j, P, hp⟩ := h.2 x
  have ht := point_increment_le hs hx (hp.mono fun _ h' => h'.projection h.1)
  have ha := (W.domain_isGreatest Y).2 ⟨x, hx, rfl⟩
  omega

theorem LocalHodgeQuotient.projectionRanks (h : V.LocalHodgeQuotient W)
    (hs : M.Smooth) (hle : Z ≤ Y) :
    Filtered.ProjectionRanks (V.data.a Z) (V.data.a Y) (W.data.a Z) (W.data.a Y) := by
  obtain ⟨x, hx, ha⟩ := (V.domain_isGreatest Z).1
  have hb := h.max_of_max hs hx ha
  obtain ⟨i, j, P, hp⟩ := h.2 x
  obtain ⟨hi, hj, hc⟩ := hp.self
  have ht : M.Near x (V.ChartProjection W i j P.l) := hp.mono fun _ h' => h'.projection h.1
  obtain ⟨_, _, hm, hst⟩ := ht.self
  obtain ⟨y, hy, hl, hr, hgen⟩ := exists_generic_projection hs (hle hx) ht
  let U := V.chartLieSpace hy
  let F := parabolicSpace V.label (V.H i x)
  let D := parabolicSpace W.label (W.H j x)
  let K := U ⊓ P.l.ker
  let T := U.map P.l
  have hv := V.near_filtered_rank_ge hs hi K
  have hw := W.near_filtered_rank_ge hs hj T
  obtain ⟨z, _, hzi, hq, ⟨hz, hkv, htw⟩, hzu, haz, hbz⟩ := hgen _ (hp.and (hv.and hw))
  have hsU : Filtered.Strict P.l F D U := by
    apply hc.filtered_strict (V.polarized i x hi).basis (W.polarized j x hj).basis
      (V.markedGroup_rational hy) ((torus_le_pointGroup _ _ _).trans hl)
    intro A hA
    have hAz : A ∈ V.chartLieSpace hzi := hzu.symm ▸ (show A ∈ V.chartLieSpace hy from hA)
    exact hz.2.2.respects_lie (V.polarized i z hzi).basis hAz
  have hky : Filtered.rank F K ≤ V.data.a Y - W.data.a Y := by
    rw [← haz, ← hbz, hq.increment hzi, hzu]
    exact hkv
  have hty : Filtered.rank D T ≤ W.data.a Y := by
    obtain ⟨_, hzj, ht', _⟩ := hq
    rw [← hbz, W.chart_orbitRank hzj, ← ht', hzu]
    exact htw
  have he : Filtered.rank D T = W.data.a Y := by
    have he' : Filtered.rank F U - Filtered.rank D T = Filtered.rank F K := hsU.rank_sub_image
    change Filtered.rank F U = _ at hr
    omega
  have hlu : V.chartLieSpace hi ≤ U := lieSpace_mono (V.markedGroup_rational hi) (V.markedGroup_rational hy) hl
  have hR := Filtered.ProjectionRanks.of_map P.l hlu hst hsU
  change Filtered.ProjectionRanks (Filtered.rank F _) (Filtered.rank F U)
    (Filtered.rank D _) (Filtered.rank D T) at hR
  rw [hm, he] at hR
  change Filtered.rank F U = _ at hr
  rw [hr] at hR
  rw [← ha, ← hb, V.chart_orbitRank hi, W.chart_orbitRank hj]
  exact hR

theorem LocalHodgeQuotient.increment (h : V.LocalHodgeQuotient W) (hs : M.Smooth) (hle : Z ≤ Y) :
    V.data.a Z - W.data.a Z ≤ V.data.a Y - W.data.a Y :=
  (h.projectionRanks hs hle).increment

end Variation
end ZilberPink.Coordinates
