import ZilberPink.CMSubmersiveRank
import ZilberPink.BKUFullChart
import ZilberPink.RationalSweepPiece

/-!
# Descent at submersive period charts

The source dimension can exceed the period rank. Complete a
submersive chart by adjoining weight-zero Legendre systems on a
stable open. The codimension inequality for a special subvariety
absorbs the increase in orbit dimension on this open.
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (hb : B.M.StableOverAlgebraics)
    {x : B.X} {Y : Subvariety B.X}

namespace Variation

include hb in
/-- An algebraic CM point can be found arbitrarily close to the given
point on any special subvariety through it. -/
theorem frequently_algebraicCM_of_submersion (h : V.SubmersivePeriodAt x)
    (hx : x ∈ (Y : Set B.X)) (hY : Y ∈ V.data.special) :
    ∃ᶠ t in 𝓝 (B.M.point x), B.M.value t ∈ (Y : Set B.X) ∧
      V.pointOrbitRank (B.M.value t) = 0 ∧ B.M.AlgebraicPoint (B.M.value t) := by
  obtain ⟨d,L,F,hF,hr⟩ := h
  obtain ⟨P,hp,z,s,W,N,K,hσ,hz,hK,hk,hw,hpnt,ha⟩ := V.exists_full_chart hb L hF hr
  obtain ⟨Z,hZ,he⟩ := RationalSweep.exists_lift P (le_whole Y) ⟨x,hx,z,hz⟩
  have hz' : z ∈ (Z : Set P.B.X) := by rw [hZ]; exact show P.val z ∈ (Y : Set B.X) from hz.symm ▸ hx
  have hg := ha Z
  have hd : sdim (whole B.X) = (d : ℤ) := congrArg (fun k : ℕ => (k : ℤ)) (B.M.immersedPlot_dimension L).symm
  have hm := P.regular.sdim_imageClosure_eq_of_injOn Z P.embedding.injective.injOn
  rw [he] at hg hm
  have hc : sdim (whole B.X) - sdim Y ≤ V.data.a (whole B.X) - V.data.a Y :=
    (V.data_bounds B.smooth).codim_le hY (le_whole Y)
  have ht := W.frequently_algebraicCM_of_fullPeriodAt hp ⟨d,N,K,hK,hk,hw⟩ hz'
    (show W.data.a Z ≤ sdim Z by omega)
  intro hn
  let Q := fun y : B.X => ¬ (y ∈ (Y : Set B.X) ∧ V.pointOrbitRank y = 0 ∧ B.M.AlgebraicPoint y)
  have hQ : B.M.Near (P.val z) Q := by rw [hz]; exact (B.M.eventually_point_iff x Q).mp hn
  have hu := (P.B.M.eventually_point_iff z (fun t => Q (P.val (P.B.M.value t)))).mpr (P.regular.preimage_near hQ)
  obtain ⟨t,⟨ht',h₀,_,halg⟩,hn'⟩ := (ht.and_eventually hu).exists
  let u := P.B.M.value t
  have hi : 0 ≤ V.pointOrbitRank (P.val u) := Filtered.rank_nonneg _ _
  rw [hZ] at ht'
  apply hn'
  refine ⟨ht',le_antisymm ((hpnt u).trans_eq h₀) hi,(hb.singleton_iff_algebraicPoint _).mp ?_⟩
  apply hb.defined_of_mapsTo isClosed_singleton
  rintro σ _ rfl
  rw [←hσ,hp.act_of_algebraicPoint σ halg]
  exact mem_singleton _

include hb in
/-- For a filling period map on a stable base, algebraic points of
orbit dimension zero are dense in the classical topology. -/
theorem dense_algebraic_rank_zero (h : V.data.a (whole B.X) ≤ V.data.p (whole B.X)) :
    Dense {t : B.M.Points | V.pointOrbitRank (B.M.value t) = 0 ∧ B.M.AlgebraicPoint (B.M.value t)} := by
  let S := {t : B.M.Points | V.pointOrbitRank (B.M.value t) = 0 ∧ B.M.AlgebraicPoint (B.M.value t)}
  have hd : Dense (closure S) := by
    refine (V.dense_submersivePeriodAt h).mono ?_
    intro t ht
    have hs : whole B.X ∈ V.data.special := fun _ hk => (not_lt_of_ge (le_whole _) hk).elim
    exact mem_closure_iff_frequently.mpr ((V.frequently_algebraicCM_of_submersion hb ht
      (mem_univ _) hs).mono fun _ hg => hg.2)
  intro t
  simpa only [closure_closure] using hd t

include hb in
theorem special_defined_of_submersion (h : V.SubmersivePeriodAt x)
    (hx : x ∈ (Y : Set B.X)) (hY : Y ∈ V.data.special) :
    Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) := by
  obtain ⟨t,ht,_,ha⟩ := (V.frequently_algebraicCM_of_submersion hb h hx hY).exists
  rw [←V.pathSpecial_eq_smooth B.smooth] at hY
  exact (V.pathSpecial_defined_iff_algebraicPoint hb hY).mpr ⟨B.M.value t,ht,ha⟩

theorem envelope_of_submersion (h : V.SubmersivePeriodAt x) :
    V.data.a (hb.envelope (point x)) = V.pointOrbitRank x := by
  rw [← V.domain_point]
  apply (V.domain_envelope_iff_all_specials_defined hb).mpr
  intro Y hY hx
  rw [V.pathSpecial_eq_smooth B.smooth] at hY
  exact V.special_defined_of_submersion hb h (hx rfl) hY

end Variation

end
end ZilberPink.Coordinates
