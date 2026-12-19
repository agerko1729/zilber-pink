import ZilberPink.AAETangent

/-!
# Paths in a regular implicit region and persistence of its complex prime
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation Set Metric
open scoped Topology
noncomputable section

variable {n : ℕ} {p : PolyField n} {s : Finset (Fin n)} {x y : Vec n} {U : Set (Vec n)}

def regularRegion (s : Finset (Fin n)) (p : PolyField n) (U : Set (Vec n)) : Set (Vec n) :=
  {w | w ∈ U ∧ (atPoint p w).det ≠ 0 ∧ ∀ i ∈ s, eval w (p i) = 0}

theorem Chart.prime_eq_at_regular (A : Chart s p x) (B : Chart s p y) (h : ∀ i ∈ s, eval x (p i) = 0)
    (hy : y ∈ PrimeChart.locus A.prime) : B.prime = A.prime := by
  have hz (i) (hi : i ∈ s) := hy _ (A.row_mem h hi)
  have he := B.prime_le hz hy fun _ hi => A.row_mem h hi
  exact le_antisymm he (A.prime_le h (fun q hq => A.center_mem _ (he hq)) (fun _ hi => B.row_mem hz hi))

theorem Chart.near_region (A : Chart s p x) (ho : IsOpen U) (hx : x ∈ regularRegion s p U) :
    ∀ᶠ y in 𝓝 x, y ∈ regularRegion s p U → JoinedIn (regularRegion s p U) x y ∧ y ∈ PrimeChart.locus A.prime := by
  have ht : Tendsto A.c (𝓝 0) (𝓝 x) := by simpa only [A.center] using A.analytic.continuousAt.tendsto
  have hd : eval x (jac p).det ≠ 0 := by rw [RingHom.map_det]; exact A.det
  have hm : ∀ᶠ t in 𝓝 0, AnalyticAt ℂ A.c t ∧ A.c t ∈ regularRegion s p U := by
    filter_upwards [A.analytic.eventually_analyticAt,ht.eventually (ho.mem_nhds hx.1),
      ht.eventually ((jac p).det.continuous_eval.continuousAt.eventually_ne hd),A.eventually_locus hx.2.2] with t ha hu hd hh
    rw [RingHom.map_det] at hd
    exact ⟨ha,hu,hd,fun i hi => hh _ (A.row_mem hx.2.2 hi)⟩
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp hm
  let V := ball (0 : Vec (dimension s)) r
  have hv : ContinuousOn A.c V := fun _ h => (hm h).1.continuousAt.continuousWithinAt
  have he : Tendsto A.q (𝓝 x) (𝓝 0) := by simpa only [A.zero] using A.back.continuousAt.tendsto
  filter_upwards [A.recovers,A.locus_iff hx.2.2,he.eventually (ball_mem_nhds _ hr)] with y hy hh hV h
  have hr' : A.c (A.q y) = y := hy fun i hi => sub_eq_zero.mpr ((h.2.2 i hi).trans (hx.2.2 i hi).symm)
  have hz := mem_ball_self (x:= (0:Vec (dimension s))) hr
  have hp := (((convex_ball _ _).isPathConnected ⟨_,hz⟩).joinedIn _ hz _ hV).map_continuousOn hv
  rw [A.center,hr'] at hp
  exact ⟨hp.mono (by rintro _ ⟨v,hv,rfl⟩; exact (hm hv).2),hh.mpr h.2.2⟩

theorem Chart.region_component (A : Chart s p x) (ho : IsOpen U) (hx : x ∈ regularRegion s p U)
    (hy : y ∈ connectedComponentIn (regularRegion s p U) x) :
    JoinedIn (regularRegion s p U) x y ∧ y ∈ PrimeChart.locus A.prime := by
  let T := regularRegion s p U
  let C := connectedComponentIn T x
  let B (w : C) := Classical.choice (exists_chart s (connectedComponentIn_subset T x w.property).2.1)
  let P := fun w : C => JoinedIn T x w.val ∧ (B w).prime = A.prime
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro w
    have hw := connectedComponentIn_subset T x w.property
    filter_upwards [(continuous_subtype_val.tendsto w).eventually ((B w).near_region ho hw)] with v hv
    obtain ⟨hp,hv⟩ := hv (connectedComponentIn_subset T x v.property)
    have he := (B w).prime_eq_at_regular (B v) hw.2.2 hv
    exact propext ⟨fun h => ⟨h.1.trans hp.symm,he.symm.trans h.2⟩,fun h => ⟨h.1.trans hp,he.trans h.2⟩⟩
  letI : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  let a : C := ⟨x,mem_connectedComponentIn hx⟩
  let b : C := ⟨y,hy⟩
  have ha : P a := ⟨JoinedIn.refl hx,A.prime_eq_at_regular (B a) hx.2.2 A.center_mem⟩
  have hb : P b := (hl.apply_eq_of_preconnectedSpace a b) ▸ ha
  exact ⟨hb.1,hb.2 ▸ (B b).center_mem⟩

end
end ZilberPink.Precision.Locus
