import Mathlib.Topology.LocallyConstant.Basic
import ZilberPink.ChartGluing

/-!
# Plot ranks on a connected parameter region

On overlapping open sets, dense attainment of the group maximum, together
with attainment of the orbit maximum there, identifies both local maxima.
Connectedness makes this pair constant. No common marking is required.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}

theorem localRanks_of_neighborhoods (V : Variation M r) {f : Vec d → X} {U : Set (Vec d)}
    (ho : IsOpen U) (hc : IsConnected U)
    (h : ∀ x ∈ U, ∃ T, IsOpen T ∧ x ∈ T ∧ T ⊆ U ∧ V.LocalRanks f T) :
    V.LocalRanks f U := by
  have hlocal : ∀ x : U, ∃ T, IsOpen T ∧ (x : Vec d) ∈ T ∧ T ⊆ U ∧ V.LocalRanks f T :=
    fun x => h x x.property
  choose T hopen hmem hsub hr using hlocal
  choose g a hb hd using hr
  let ranks (x : U) := (g x, a x)
  have hle (x y : U) (hov : (T x ∩ T y).Nonempty) : ranks x ≤ ranks y := by
    obtain ⟨t, htx, hty⟩ := hov
    let O : Set (T x) := Subtype.val ⁻¹' T y
    have hO : IsOpen O := (hopen y).preimage continuous_subtype_val
    obtain ⟨v, hv, hy⟩ := (hd x).exists_mem_open hO ⟨⟨t, htx⟩, hty⟩
    have hv' := (hb x v v.property).2.2 hv
    exact ⟨hv.symm.le.trans (hb y v hy).1, hv'.symm.le.trans (hb y v hy).2.1⟩
  have hlc : IsLocallyConstant ranks := by
    apply (IsLocallyConstant.iff_eventually_eq ranks).mpr
    intro x
    have hx : {y : U | (y : Vec d) ∈ T x} ∈ 𝓝 x :=
      ((hopen x).preimage continuous_subtype_val).mem_nhds (hmem x)
    filter_upwards [hx] with y hy
    exact le_antisymm (hle y x ⟨y, hmem y, hy⟩) (hle x y ⟨y, hy, hmem y⟩)
  haveI : PreconnectedSpace U := Subtype.preconnectedSpace hc.isPreconnected
  obtain ⟨x, hx⟩ := hc.nonempty
  let u : U := ⟨x, hx⟩
  have hg (y : U) : g y = g u := congrArg Prod.fst (hlc.apply_eq_of_preconnectedSpace y u)
  have ha (y : U) : a y = a u := congrArg Prod.snd (hlc.apply_eq_of_preconnectedSpace y u)
  refine ⟨g u, a u, ?_, dense_iff_inter_open.mpr ?_⟩
  · intro t ht
    let y : U := ⟨t, ht⟩
    rw [← hg y, ← ha y]
    exact hb y t (hmem y)
  · intro O hO ⟨y, hy⟩
    let W : Set (T y) := Subtype.val ⁻¹' (Subtype.val '' O)
    have hw : IsOpen W := (ho.isOpenMap_subtype_val O hO).preimage continuous_subtype_val
    obtain ⟨v, hv, t, ht, he⟩ := (hd y).exists_mem_open hw ⟨⟨y, hmem y⟩, y, hy, rfl⟩
    refine ⟨t, ht, ?_⟩
    change V.dimPointLie (f t) = g u
    rw [he, ← hg y]
    exact hv

end ZilberPink.Coordinates.Variation
