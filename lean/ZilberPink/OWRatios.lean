import ZilberPink.OWWedge
import ZilberPink.OWRelations

/-!
# Relations determined by wedge ratios

For a maximal independent selection, every coefficient expressing
another entry in this basis occurs as a ratio of proportional
alternating tensors. If a field automorphism fixes these ratios,
the original and conjugate lists have the same linear relations
with the relation coefficients held fixed.
-/

namespace ZilberPink.OrbitDescent

variable {I J K : Type*} [Field K] [Fintype I]

private lemma relations_of_coefficients {l : ℕ} (p : Fin l → I) (a : I → Fin l → K)
    (u v : I → J → K) (hi : LinearIndependent K (u ∘ p))
    (hu : ∀ i, ∑ k, a i k • u (p k) = u i) (hv : ∀ i, ∑ k, a i k • v (p k) = v i)
    (c : I → K) (h : ∑ i, c i • u i = 0) : ∑ i, c i • v i = 0 := by
  obtain ⟨T, hT⟩ := exists_linear_of_relations (K := K) (u ∘ p) (v ∘ p) (by
    intro b hb
    have he := Fintype.linearIndependent_iff.mp hi b hb
    simp [he])
  have he (i : I) : T (u i) = v i := by
    rw [← hu i, map_sum, ← hv i]
    exact Finset.sum_congr rfl fun j _ => (T.map_smul _ _).trans (congrArg _ (hT j))
  simpa only [map_sum, map_smul, he, map_zero] using congrArg T h

theorem relations_iff_of_fixed_ratios [Fintype J] (σ : K ≃+* K) (u : I → J → K)
    (h : ∀ (l : ℕ) (p q : Fin l → I) (a : K),
      wedge u p ≠ 0 → wedge u q = a • wedge u p → σ a = a) (c : I → K) :
    (∑ i, c i • u i = 0) ↔ (∑ i, c i • (σ ∘ u i) = 0) := by
  classical
  obtain ⟨b, hb, he, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range u)
  choose p hp using hb
  have hp' : u ∘ p = b := funext hp
  have hind : LinearIndependent K (u ∘ p) := hp'.symm ▸ hi
  have hn := (wedge_ne_zero_iff u p).mpr hind
  let v := fun i => σ ∘ u i
  have hind' : LinearIndependent K (v ∘ p) := by
    apply (wedge_ne_zero_iff v p).mp
    intro hv
    apply hn
    funext t
    apply σ.injective
    rw [Pi.zero_apply, map_zero]
    exact (congrFun (map_wedge σ.toRingHom u p) t).trans (congrFun hv t)
  let l := Module.finrank K (Submodule.span K (Set.range u))
  have hmem (i : I) : u i ∈ Submodule.span K (Set.range (u ∘ p)) := by
    rw [hp', he]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hmem i)
  have hf (i : I) (k : Fin l) : σ (a i k) = a i k :=
    h l p (Function.update p k i) _ hn (wedge_update u p i (a i) (ha i) k)
  have hv (i : I) : ∑ k, a i k • v (p k) = v i := by
    funext j
    have hh := congrArg σ (congrFun (ha i) j)
    simpa only [v, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      map_sum, map_mul, hf] using hh
  exact ⟨relations_of_coefficients p a u v hind ha hv c,
    relations_of_coefficients p a v u hind' hv ha c⟩

end ZilberPink.OrbitDescent
