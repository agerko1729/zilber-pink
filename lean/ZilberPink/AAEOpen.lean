import ZilberPink.AAEHead
import ZilberPink.AAESelect

/-!
# Local surjectivity of projections of exact affine loci
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial
open scoped Topology

variable {n m : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ}

private theorem lift_one {z : ℕ → Vec (n+1)} {x : ℕ → Vec n}
    (G : MaximalSystem L u z) (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (he : x = fun a => Fin.tail (z a)) :
    ∀ᶠ a in (L : Filter ℕ), LocallyOnto Fin.succ (z a) (G.prime a) (N.prime a) := by
  subst x
  exact G.tail_onto N hu

theorem MaximalSystem.exact_onto {z : ℕ → Vec m} (G : MaximalSystem L u z) {n : ℕ} (i : Fin n ↪ Fin m)
    (N : MaximalSystem L u (fun a => z a ∘ i)) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), LocallyOnto i (z a) (G.prime a) (N.prime a) := by
  classical
  by_cases hs : Function.Surjective i
  · let e := Equiv.ofBijective i ⟨i.injective,hs⟩
    let f := fun w : Vec n => w ∘ e.symm
    have he (v : Vec m) : f (v ∘ i) = v := funext fun k => congrArg v (e.apply_symm_apply k)
    have hc : Continuous f := continuous_pi fun j => continuous_apply (e.symm j)
    have h := G.exact_projection_mem N e.symm.toEmbedding hu (.of_forall fun a => (he _).symm)
    filter_upwards [h] with a h U hU
    have ht : Tendsto f (𝓝 (z a ∘ i)) (𝓝 (z a)) := by
      simpa only [he] using (hc.continuousAt (x := z a ∘ i)).tendsto
    filter_upwards [ht.eventually hU] with w hw hN
    refine ⟨f w,hw,fun q hq => ?_,funext fun j => congrArg w (e.symm_apply_apply j)⟩
    exact (eval_rename _ _ _).symm.trans (hN _ (h q hq))
  have hlt : n < m := by
    simpa only [Fintype.card_fin] using Fintype.card_lt_of_injective_not_surjective _ i.injective hs
  obtain ⟨k,hk⟩ : ∃ k, k ∉ Set.range i := not_forall.mp hs
  let j : Fin (n+1) ↪ Fin m := ⟨Fin.cons k i,Fin.cons_injective_iff.mpr ⟨hk,i.injective⟩⟩
  let y := fun a => z a ∘ j
  obtain ⟨M⟩ := exists_maximalSystem hu y
  have he (v : Vec m) : Fin.tail (v ∘ j) = v ∘ i := by
    rw [show v ∘ j = Fin.cons (v k) (v ∘ i) from Fin.comp_cons ..,Fin.tail_cons]
  filter_upwards [MaximalSystem.exact_onto G j M hu,lift_one M N hu (funext fun a => (he _).symm)] with a h h' U hU
  have hh := h' _ (h U hU)
  change ∀ᶠ w in 𝓝 (Fin.tail (z a ∘ j)), _ at hh
  rw [he] at hh
  filter_upwards [hh] with w hw hN
  obtain ⟨t,ht,ht',hw⟩ := hw hN
  obtain ⟨v,hv,hG,hv'⟩ := ht ht'
  exact ⟨v,hv,hG,(he v).symm.trans ((congrArg Fin.tail hv').trans hw)⟩
termination_by m - n
decreasing_by omega

end ZilberPink.Precision.Locus
