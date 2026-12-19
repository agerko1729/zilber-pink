import ZilberPink.CMIndexScalar
import ZilberPink.CMHeckeValues

/-!
# Galois invariance of nonscalar diagonal occurrences
-/

namespace ZilberPink.Legendre.CM

open Delta
noncomputable section

private theorem match_complement {I : Type} [Fintype I] {f g : I → ℂ}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) (p : I → Prop)
    (hp : ∀ i, p i → f i = g i) (c : ℂ) :
    (∃ i, ¬ p i ∧ f i = c) ↔ (∃ i, ¬ p i ∧ g i = c) := by
  classical
  let u := (Finset.univ : Finset I).val
  have he : (u.filter p).map f = (u.filter p).map g :=
    Multiset.map_congr rfl fun i hi => hp i (Multiset.mem_filter.mp hi).2
  have hh : (u.filter fun i => ¬ p i).map f = (u.filter fun i => ¬ p i).map g := by
    change u.map f = u.map g at h
    rw [← Multiset.filter_add_not p u,Multiset.map_add,Multiset.map_add,he] at h
    exact add_left_cancel h
  have hv (v : I → ℂ) : c ∈ (u.filter fun i => ¬ p i).map v ↔ ∃ i, ¬ p i ∧ v i = c := by
    simp [u]
  rw [← hv,← hv,hh]

theorem returns_map_iff {N : ℕ} (hN : 0 < N) {σ : ℂ ≃+* ℂ} {z w : ℂ}
    (hz : 0 < z.im) (hw : 0 < w.im) (he : σ (J z) = J w) :
    Returns N z ↔ Returns N w := by
  have ht := map_heckeValues hN hz hw he
  simp only [heckeValues,Multiset.map_map,Function.comp_def] at ht
  have hp (A : Rep N) (h : ScalarOrbit A.mat) :
      σ (J (frac A.mat z)) = J (frac A.mat w) := by
    rw [h.value (A.det_pos hN) hz,h.value (A.det_pos hN) hw,he]
  have hh := match_complement ht (fun A => ScalarOrbit A.mat) hp (J w)
  change _ ↔ Returns N w at hh
  rw [← hh]
  simp only [Returns,← he,σ.injective.eq_iff]

end
end ZilberPink.Legendre.CM
