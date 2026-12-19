import ZilberPink.BoxHilbertDivisors
import ZilberPink.BoxHilbertSwap
import ZilberPink.BoxHilbertLagrange

/-!
# Finitely many possible divisors in one further variable

Specialize the further variable at a fixed grid before specializing the
base. After interchanging the two variables, the grid has more nodes
than the degree of every divisor of the specialized bivariate equation.
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Bivariate Filter
variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
variable {ι : Type} {l : Filter ι} {K : ι → Type} [∀ i, Field (K i)] {φ : (i : ι) → R →+* K i}

theorem Good.biDivisors (h : Good l φ) (p : BiPoly R) (hp : p.Monic) :
    ∃ S : Finset (BiPoly R), ∀ᶠ i in l, ∀ g : BiPoly (K i), g.Monic → g ∣ biMap (φ i) p →
      ∃ q ∈ S, biMap (φ i) q = g := by
  classical
  let d := (swap p).natDegree
  let v := fun j : Fin (d+1) => algebraMap ℚ R (node j)
  have hd (i) (g : BiPoly (K i)) (hg : g ∣ biMap (φ i) p) : (swap g).natDegree ≤ d := by
    obtain ⟨w,hw⟩ := hg
    have hn : swap (biMap (φ i) p) ≠ 0 := fun he =>
      (hp.map (mapRingHom (φ i))).ne_zero (swap.injective (he.trans (map_zero swap).symm))
    have ht : swap g ∣ swap (biMap (φ i) p) := ⟨swap w,by rw [hw,map_mul]⟩
    refine (natDegree_le_of_dvd ht hn).trans ?_
    rw [swap_map]
    exact natDegree_map_le
  choose S hS using fun j => h.divisors (slice (v j) p) (hp.map _)
  let A := (j : Fin (d+1)) → (S j : Type)
  let c := (C : R →+* Polynomial R).comp (algebraMap ℚ R)
  let q := fun a : A => swap (interpolate c (fun j => (a j).val))
  refine ⟨Finset.univ.image q,?_⟩
  filter_upwards [eventually_all.mpr hS] with i hS g hm hg
  have hv (j) : ∃ t : (S j : Type), t.val.map (φ i) = slice (φ i (v j)) g := by
    obtain ⟨t,ht,ht'⟩ := hS j (slice (φ i (v j)) g) (hm.map _) (by
      rw [← slice_map]
      exact map_dvd (slice (φ i (v j))) hg)
    exact ⟨⟨t,ht⟩,ht'⟩
  choose a ha using hv
  refine ⟨q a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,?_⟩
  apply (swap (R:=K i)).injective
  rw [swap_map,show swap (q a) = interpolate c (fun j => (a j).val) from swap_swap_apply _]
  apply map_interpolate _ _ _ _ (hd i g hg)
  intro j
  change (a j).val.map (φ i) = (swap g).eval ((C (v j)).map (φ i))
  rw [ha,slice_swap,map_C]

end
end ZilberPink.BoxHilbert
