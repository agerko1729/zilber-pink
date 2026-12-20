import ZilberPink.SpinPermuteFinite
import ZilberPink.SpinPermuteDimension
import ZilberPink.SpinPermuteEquation

/-!
# Countable subvariety covers of a scalar analytic incidence

Only the divisorial members of the covering family are required to
be arithmetic. Their equations force the incidence to persist along
the arithmetic closure of its center.
-/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)

theorem finite_divisor_cover {S : Set (Subvariety (obj p hp).X)} (hc : S.Countable) (hn : whole (obj p hp).X ∉ S)
    {f : (obj p hp).X → ℂ} {x : (obj p hp).X} (hf : (obj p hp).M.GermAnalytic f x)
    (h : (obj p hp).M.Near x (fun y => f y = 0 → y ∈ locus S)) :
    ∃ F : Finset (Subvariety (obj p hp).X), (∀ Y ∈ F, Y ∈ S ∧ sdim Y+1 = d) ∧
      (obj p hp).M.Near x (fun y => f y = 0 → ∃ Y ∈ F, y ∈ (Y : Set (obj p hp).X)) := by
  classical
  obtain ⟨F,hF,hh⟩ := finite_subvariety_cover hp hc hf h
  refine ⟨F.filter (fun Y => sdim Y+1 = d),?_,(hf.near.and hh.near).mono ?_⟩
  · intro Y hY
    exact ⟨hF (Finset.mem_filter.mp hY).1,(Finset.mem_filter.mp hY).2⟩
  intro y hy hz
  obtain ⟨Y,hY,hk,hh⟩ := incident_divisor hp (fun h => hn (hF h)) hy.1 hz hy.2
  exact ⟨Y,Finset.mem_filter.mpr ⟨hY,hk⟩,hh⟩

theorem persists {S : Set (Subvariety (obj p hp).X)} (hc : S.Countable) (hn : whole (obj p hp).X ∉ S)
    (ha : ∀ Y ∈ S, sdim Y + 1 = d → Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X))
    {f : (obj p hp).X → ℂ} {x : (obj p hp).X} (hf : (obj p hp).M.GermAnalytic f x) (hx : f x = 0)
    (h : (obj p hp).M.Near x (fun y => f y = 0 → y ∈ locus S)) :
    (obj p hp).M.Near x (fun y => y ∈ (obj p hp).M.arithmeticClosure {x} → f y = 0) := by
  classical
  obtain ⟨F,hF,hh⟩ := finite_divisor_cover hp hc hn hf h
  let B := obj p hp
  have hs (Y : F) : (Y.val : Set B.X) ≠ univ := by
    intro he
    have h : Y.val = whole B.X := SetLike.coe_injective he
    exact hn (h ▸ (hF _ Y.property).1)
  choose q hq he using fun Y : F => exists_equation hp (ha _ (hF _ Y.property).1 (hF _ Y.property).2) (hs Y)
  refine persists_of_equation hp hf hx (q:=∏ Y, q Y) (Finset.prod_ne_zero_iff.mpr fun Y _ => hq Y) ?_
  refine hh.mono fun y hy hz => ?_
  obtain ⟨Y,hY,hy⟩ := hy hz
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨Y,hY⟩ : F)) (he ⟨Y,hY⟩ y hy)

end
end ZilberPink.Coordinates.ScalarIncidence
