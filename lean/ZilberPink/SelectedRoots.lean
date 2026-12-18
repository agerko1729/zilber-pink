import ZilberPink.ProperProjection
import ZilberPink.RootProduct
import ZilberPink.SimpleFiber

/-!
# Selecting roots by a relatively open and closed subset

Select the values attained by points outside a fixed open V.
On fibers where this condition is also open, both upper and
lower semicontinuity hold. Simple roots then give a holomorphic
product without a choice of global ordering.
-/

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n d : ℕ} (P : Spec n) [Algebra (Pol d) (Coord P)]
    [Algebra.IsIntegral (Pol d) (Coord P)]

noncomputable def selectedRoots (V : Set (Vec n)) (q : Pol n) (t : Vec d) : Finset ℂ := by
  classical
  let f := minpoly (Pol d) (coordMap P q)
  exact (f.map (MvPolynomial.eval t)).roots.toFinset.filter fun z =>
    ∃ g : Coord P →ₐ[ℂ] ℂ, Above g t ∧ g ∘ coords P ∉ V ∧ g (coordMap P q) = z

theorem mem_selectedRoots {V : Set (Vec n)} {q : Pol n} {t : Vec d} {z : ℂ} :
    z ∈ selectedRoots P V q t ↔
      ∃ g : Coord P →ₐ[ℂ] ℂ, Above g t ∧ g ∘ coords P ∉ V ∧ g (coordMap P q) = z := by
  classical
  rw [selectedRoots, Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  rintro ⟨g, hg, _, rfl⟩
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := Pol d) (coordMap P q))
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hm.map _).ne_zero, Polynomial.IsRoot.def,
    ← Polynomial.eval₂_eq_eval_map]
  exact hg.root _

theorem selectedRoots_root (V : Set (Vec n)) (q : Pol n) (t : Vec d) (z : ℂ)
    (h : z ∈ selectedRoots P V q t) :
    (minpoly (Pol d) (coordMap P q)).eval₂ (MvPolynomial.eval t) z = 0 := by
  obtain ⟨g, hg, _, rfl⟩ := (mem_selectedRoots P).mp h
  exact hg.root _

theorem selectedRoots_upper {V : Set (Vec n)} (hv : IsOpen V) (q : Pol n) (t : Vec d)
    (W : Set ℂ) (hw : IsOpen W) (h : (↑(selectedRoots P V q t) : Set ℂ) ⊆ W) :
    ∀ᶠ u in 𝓝 t, (↑(selectedRoots P V q u) : Set ℂ) ⊆ W := by
  let U := V ∪ (fun x => MvPolynomial.eval x q) ⁻¹' W
  have hU : IsOpen U := hv.union (hw.preimage q.continuous_eval)
  have hh (g : Coord P →ₐ[ℂ] ℂ) (hg : Above g t) : g ∘ coords P ∈ U :=
    or_iff_not_imp_left.mpr fun hV => h ((mem_selectedRoots P).mpr ⟨g, hg, hV, (eval_coordMap P g q).symm⟩)
  filter_upwards [upper_lift P hU hh] with u hu z hz
  obtain ⟨g, hg, hV, rfl⟩ := (mem_selectedRoots P).mp hz
  rw [← eval_coordMap]
  exact (hu g hg).resolve_left hV

variable [IsScalarTower ℂ (Pol d) (Coord P)] [FaithfulSMul (Pol d) (Coord P)]

theorem selectedRoots_lower {U V : Set (Vec n)} (hu : IsOpen U) (q : Pol n) (t : Vec d)
    (hc : ∀ᶠ v in 𝓝 t, ∀ g : Coord P →ₐ[ℂ] ℂ, Above g v → (g ∘ coords P ∈ U ↔ g ∘ coords P ∉ V))
    (z : ℂ) (hz : z ∈ selectedRoots P V q t) (W : Set ℂ) (hw : W ∈ 𝓝 z) :
    ∀ᶠ v in 𝓝 t, ∃ w ∈ selectedRoots P V q v, w ∈ W := by
  obtain ⟨g, hg, hV, he⟩ := (mem_selectedRoots P).mp hz
  have hU := hu.mem_nhds ((hc.self_of_nhds g hg).mpr hV)
  have hW : (fun x => MvPolynomial.eval x q) ⁻¹' W ∈ 𝓝 (g ∘ coords P) := by
    apply q.continuous_eval.continuousAt.preimage_mem_nhds
    rwa [eval_coordMap, he]
  filter_upwards [hc, hg.near_lift (coords P) (inter_mem hU hW)] with v hc hl
  obtain ⟨k, hk, hu', hw'⟩ := hl
  exact ⟨_, (mem_selectedRoots P).mpr ⟨k, hk, (hc k hk).mp hu', (eval_coordMap P k q).symm⟩, hw'⟩

/-- A function of the coordinates separates the center from all
points of the same fiber outside V. This persists nearby. -/
theorem exists_separating_value {V : Set (Vec n)} (hv : IsOpen V)
    {g : Coord P →ₐ[ℂ] ℂ} {t : Vec d} (hg : Above g t) (hy : g ∘ coords P ∈ V) :
    ∃ q : Pol n, ∀ᶠ v in 𝓝 t, ∃ k : Coord P →ₐ[ℂ] ℂ, Above k v ∧
      k (coordMap P q) ∉ selectedRoots P V q v := by
  let f := fun i => minpoly (Pol d) (coords P i)
  have hm (i) : (f i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (coords P i))
  obtain ⟨q, hq⟩ := exists_root_separator hm t (g ∘ coords P)
  obtain ⟨W, hW, ht⟩ := roots_near_tuple hm hq (hv.mem_nhds hy)
  refine ⟨q, ?_⟩
  filter_upwards [ht, hg.near_lift (coords P) (q.continuous_eval.continuousAt.preimage_mem_nhds hW)]
    with v hv hl
  obtain ⟨k, hk, hw⟩ := hl
  refine ⟨k, hk, fun h => ?_⟩
  obtain ⟨k', hk', hV, he⟩ := (mem_selectedRoots P).mp h
  refine hV (hv _ (fun i => hk'.root _) ?_)
  rwa [eval_coordMap, he, ← eval_coordMap]

end ZilberPink.PrimeChart
