import Mathlib.Topology.LocallyConstant.Basic
import ZilberPink.AnalyticSheets

/-!
# Global multiplicities of finite analytic sheets

On a connected open parameter set, the number of distinct local
sheet germs is constant. An ordering can be chosen pointwise. Up
to permutation it agrees locally with an analytic list, so all
symmetric holomorphic functions of the list are holomorphic.
-/

namespace ZilberPink.ComplexGerms

open Coordinates Filter Set
open scoped Topology

variable {k n N : ℕ} {S : Vec k → Set (Vec n)} {U : Set (Vec k)}

/-- An ordering of the sheets with their analytic multiplicities.
The order may change discontinuously. -/
def SheetAssembly (S : Vec k → Set (Vec n)) (U : Set (Vec k)) (G : Fin N → Vec k → Vec n) : Prop :=
  ∀ x ∈ U, ∃ f : Fin N → Vec k → Vec n, LocalSheets S x f ∧ (∀ i, G i x = f i x) ∧
    ∀ᶠ y in 𝓝 x, ∃ e : Equiv.Perm (Fin N), ∀ i, G i y = f (e i) y

theorem exists_sheetAssembly_of_local (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ x ∈ U, ∃ (N : ℕ) (f : Fin N → Vec k → Vec n), LocalSheets S x f) :
    ∃ (N : ℕ) (G : Fin N → Vec k → Vec n), SheetAssembly S U G := by
  classical
  by_cases hU : U.Nonempty
  swap
  · exact ⟨0, fun _ _ => 0, fun x hx => (hU ⟨x, hx⟩).elim⟩
  choose m f hf using fun y : U => h y.val y.property
  haveI : PreconnectedSpace U := Subtype.preconnectedSpace hc
  have hm : IsLocallyConstant m := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    filter_upwards [(continuous_subtype_val.tendsto u).eventually (hf u).near] with v hv
    exact (hf v).length_eq hv
  obtain ⟨x₀, hx₀⟩ := hU
  let N := m ⟨x₀, hx₀⟩
  have hN (u : U) : ∃ g : Fin N → Vec k → Vec n, LocalSheets S u.val g := by
    rw [show N = m u from hm.apply_eq_of_preconnectedSpace ⟨x₀, hx₀⟩ u]
    exact ⟨f u, hf u⟩
  choose g hg using hN
  let G := fun i x => if hx : x ∈ U then g ⟨x, hx⟩ i x else 0
  refine ⟨N, G, fun x hx => ⟨g ⟨x, hx⟩, hg ⟨x, hx⟩, fun i => dif_pos hx, ?_⟩⟩
  filter_upwards [ho.mem_nhds hx, (hg ⟨x, hx⟩).near] with y hy hf'
  obtain ⟨e, he⟩ := (hg ⟨y, hy⟩).matching hf'
  exact ⟨e, fun i => (dif_pos hy).trans (he i).self_of_nhds⟩

theorem exists_sheetAssembly (ho : IsOpen U) (hc : IsPreconnected U)
    (h : ∀ x ∈ U, ∃ F : Finset (Vec k → Vec n), (∀ f ∈ F, AnalyticAt ℂ f x) ∧
      ∀ᶠ y in 𝓝 x, S y = (fun f => f y) '' (F : Set (Vec k → Vec n))) :
    ∃ (N : ℕ) (G : Fin N → Vec k → Vec n), SheetAssembly S U G := by
  refine exists_sheetAssembly_of_local ho hc fun x hx => ?_
  obtain ⟨F, ha, he⟩ := h x hx
  exact LocalSheets.of_finset F ha he

namespace SheetAssembly

variable {G : Fin N → Vec k → Vec n} (hG : SheetAssembly S U G) {x : Vec k}
include hG

theorem covers (hx : x ∈ U) : S x = range (fun i => G i x) := by
  obtain ⟨f, hf, he, _⟩ := hG x hx
  rw [funext he]
  exact hf.covers.self_of_nhds

theorem separates (hx : x ∈ U) :
    ∀ᶠ y in generic x, Function.Injective (fun i => G i y) := by
  obtain ⟨f, hf, _, he⟩ := hG x hx
  filter_upwards [hf.separates, he.filter_mono generic_le_nhds] with y hy hh
  obtain ⟨e, h⟩ := hh
  rw [funext h]
  exact hy.comp e.injective

theorem frequently_injective (hx : x ∈ U) : ∃ᶠ y in 𝓝 x, Function.Injective (fun i => G i y) :=
  (hG.separates hx).frequently.filter_mono generic_le_nhds

/-- Any symmetric holomorphic function of the parameters and ordered
list is holomorphic even at collisions. -/
theorem analytic_symmetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : Vec k × (Fin N → Vec n) → E}
    (ha : ∀ x ∈ U, AnalyticAt ℂ H (x, fun i => G i x))
    (hp : ∀ x v (e : Equiv.Perm (Fin N)), H (x, v ∘ e) = H (x, v)) :
    AnalyticOnNhd ℂ (fun x => H (x, fun i => G i x)) U := by
  intro x hx
  obtain ⟨f, hf, hc, he⟩ := hG x hx
  have hh : AnalyticAt ℂ (fun y => H (y, fun i => f i y)) x :=
    (ha x hx).comp_of_eq (analyticAt_id.prod (analyticAt_pi_iff.mpr hf.analytic))
      (Prod.ext rfl (funext hc).symm)
  apply hh.congr
  filter_upwards [he] with y hy
  obtain ⟨e, he⟩ := hy
  rw [funext he]
  exact (hp y (fun i => f i y) e).symm

theorem analytic_sum {F : Vec n → ℂ} (ha : AnalyticOnNhd ℂ F univ) :
    AnalyticOnNhd ℂ (fun x => ∑ i, F (G i x)) U := by
  apply hG.analytic_symmetric (H := fun p => ∑ i, F (p.2 i))
  · intro x hx
    apply Finset.analyticAt_fun_sum
    exact fun i _ => (ha _ (mem_univ _)).comp (analyticAt_pi_iff.mp analyticAt_snd i)
  · exact fun x v e => Equiv.sum_comp e (fun i => F (v i))

theorem analytic_prod {F : Vec n → ℂ} (ha : AnalyticOnNhd ℂ F univ) :
    AnalyticOnNhd ℂ (fun x => ∏ i, F (G i x)) U := by
  apply hG.analytic_symmetric (H := fun p => ∏ i, F (p.2 i))
  · intro x hx
    apply Finset.analyticAt_fun_prod
    exact fun i _ => (ha _ (mem_univ _)).comp (analyticAt_pi_iff.mp analyticAt_snd i)
  · exact fun x v e => Equiv.prod_comp e (fun i => F (v i))

theorem analytic_moments (a : Fin n → ℕ) :
    AnalyticOnNhd ℂ (fun x => ∑ i, ∏ j, G i x j ^ a j) U := by
  apply hG.analytic_sum (F := fun y => ∏ j, y j ^ a j)
  exact fun _ _ => Finset.analyticAt_fun_prod _ (fun j _ => (analyticAt_pi_iff.mp analyticAt_id j).fun_pow _)

end SheetAssembly
end ZilberPink.ComplexGerms
