import ZilberPink.ModularValuationGraph
import ZilberPink.ModularValuationSamples
import ZilberPink.ModularValuationDimension
import ZilberPink.ModularValuationOptima
import ZilberPink.EllipticFactorFull

/-! Arithmetic inputs of dimension one and arbitrarily large generic orbit dimension. -/

/-! Realization of the full-rank parameters in the ordinary Legendre power. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp TriangleCusp ModelObj AffineLine
variable {k : ℕ}

theorem exists_follows {a c : Vec k} {t : ℂ} (ht : ∀ i, t ≠ a i) :
    ∃ x : (power k).X, Follows a c (values (origin.slot line k) x) t := by
  choose u h₀ h₁ hu using fun i => exists_jInvariant (c i + (t-a i)⁻¹)
  let f : Fin k → origin.X → line.X := fun i _ => of (u i) (by simp [twice,h₀ i,h₁ i])
  let x := Classical.arbitrary origin.X
  let y := origin.powerMap origin line id f x
  refine ⟨y,fun i => ⟨coord_notMem (origin.slot line k i y),ht i,?_⟩⟩
  change jInvariant (coord (origin.slot line k i y)) = _
  rw [show origin.slot line k i y = f i x from origin.slot_powerMap origin line id f i x]
  exact hu i

theorem Follows.parameter_eq {a c u v : Vec k} {s t : ℂ} (h : Follows a c u s) (h' : Follows a c v t)
    {i : Fin k} (hv : jInvariant (u i) = jInvariant (v i)) : s = t := by
  rw [(h i).2.2,(h' i).2.2] at hv
  exact sub_left_inj.mp (inv_injective (add_left_cancel hv))

theorem ArrayData.full_points (E : ArrayData (Fin k)) (i : Fin k) :
    ∃ f : ℕ → (power k).X, Injective f ∧ ∀ n, f n ∈ graph E.pole E.shift ∧
      (joint k).V.pointOrbitRank (f n) = k := by
  choose f hf using fun n => exists_follows (c:=E.shift) (E.sample_ne_pole n)
  refine ⟨f,fun n m h => E.sample_injective ((hf n).parameter_eq (hf m) (i:=i) (by rw [h])),fun n => ?_⟩
  refine ⟨mem_graph.mpr (Or.inr ⟨_,hf n⟩),?_⟩
  rw [rank_ordinary,(E.free_sample n (hf n)).rank,Nat.card_fin]

end
end ZilberPink.Legendre.ModularValuation

/-! ## Arithmetic curves of large orbit dimension -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp TriangleCusp ModelObj
variable {k : ℕ}

theorem ArrayData.exists_curve (E : ArrayData (Fin k)) (hk : 3 ≤ k) :
    ∃ Y ∈ maximalMembers (inside (graph E.pole E.shift)),
      Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X) ∧
      sdim Y = 1 ∧ (joint k).V.data.p Y = 1 ∧ (joint k).V.data.a Y = k ∧
      optima (joint k).V.data.e (inside (Y : Set (power k).X)) = {Y} := by
  letI := (power k).M.noetherian
  letI := (power k).M.t1
  let i : Fin k := ⟨0,by omega⟩
  obtain ⟨f,hf,he⟩ := E.full_points i
  have hc := closed_graph E.pole E.shift
  choose G hG hx using fun n => exists_maximal_inside hc
    (show point (f n) ∈ inside (graph E.pole E.shift) from singleton_subset_iff.mpr (he n).1)
  have hg : ¬ Injective G := fun h =>
    infinite_range_of_injective h ((finite_maximalMembers_inside hc).subset (range_subset_iff.mpr hG))
  unfold Injective at hg
  push Not at hg
  obtain ⟨n,m,hh,hn⟩ := hg
  have hm : f m ∈ (G n : Set (power k).X) := by rw [hh];exact hx m rfl
  have hp : point (f n) < G n := lt_of_le_of_ne (hx n) (by
    intro e
    rw [←e] at hm
    exact hf.ne hn (show f m = f n from hm).symm)
  have hd := sdim_strictMono (power k).smooth.1 hp
  have hd' : 0 ≤ sdim (point (f n)) := Int.natCast_nonneg _
  have ht := sdim_le (hG n).1 i
  have hs : sdim (G n) = 1 := by omega
  refine ⟨G n,hG n,(stable k).component_defined hc E.graph_defined (hG n),hs,?_,?_,E.pattern.optima_eq hk (hG n).1⟩
  · have hl := standard_power_period_bound origin k (G n)
    rw [origin_dimension,zero_add] at hl
    exact (le_antisymm ((joint k).V.period_le_sdim _) hl).trans hs
  have hu := (joint k).V.domain_mono (le_whole (G n))
  rw [standard_power_domain origin k] at hu
  exact le_antisymm hu (((joint k).V.domain_isGreatest _).2 ⟨f n,hx n rfl,(he n).2⟩)

theorem exists_arithmetic_curve (k : ℕ) (hk : 3 ≤ k) :
    ∃ (E : ArrayData (Fin k)) (Y : Subvariety (power k).X), (Y : Set (power k).X) ⊆ graph E.pole E.shift ∧
      Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X) ∧
      sdim Y = 1 ∧ (joint k).V.data.p Y = 1 ∧ (joint k).V.data.a Y = k ∧
      optima (joint k).V.data.e (inside (Y : Set (power k).X)) = {Y} := by
  obtain ⟨E⟩ := exists_array (Fin k)
  obtain ⟨Y,hy,h⟩ := E.exists_curve hk
  exact ⟨E,Y,hy.1,h⟩

end
end ZilberPink.Legendre.ModularValuation
