import ZilberPink.ModularValuationGraph
import ZilberPink.ModularValuationSamples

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
