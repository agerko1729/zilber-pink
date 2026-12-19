import ZilberPink.AAURational
import ZilberPink.AAEDominance
import ZilberPink.ListVanishing

/-!
# Lifting the whole prime germ through fixed rational formulas

Low tests vanishing on the samples hold on the graph over
the prime germ of a nearby representative with gap.
-/

namespace ZilberPink.Precision

open Filter Set Coordinates Separation MvPolynomial Locus
open scoped Topology
noncomputable section

variable {m n : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x z : ℕ → Vec m} {y : ℕ → Vec n}
    {E : ℕ → Finset (JetRing m)}

theorem LowHeightList.on_rational_locus (hE : LowHeightList I u E)
    (N : MaximalSystem I u y) (i : Fin n ↪ Fin m) (he : ∀ a, z a ∘ i = y a)
    (hg : Gap I u g y) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hx : ∀ k, Moderate I u g (fun a => x a k)) (hz : ∀ k, Moderate I u g (fun a => z a k))
    (hc : ∀ k, Negligible I u g (fun a => x a k - z a k))
    (A B : Fin m → JetRing n) (ha : ∀ k e, IsAlgebraic ℚ ((A k).coeff e))
    (hb : ∀ k e, IsAlgebraic ℚ ((B k).coeff e))
    (hr : ∀ᶠ a in (I : Filter ℕ), ∀ k, eval (y a) (A k) ≠ 0 ∧ eval (y a) (A k) * z a k = eval (y a) (B k))
    (hzero : ∀ᶠ a in (I : Filter ℕ), ∀ q ∈ E a, eval (x a) q = 0) :
    ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (y a), w ∈ PrimeChart.locus (N.prime a) →
      ∀ v : Vec m, (∀ k, eval w (A k) ≠ 0 ∧ eval w (A k) * v k = eval w (B k)) →
        ∀ q ∈ E a, eval v q = 0 := by
  have he' : (fun a => z a ∘ i) = y := funext he
  subst y
  have hgap := hg.rational_lift hu hz A B ha hb hr
  have hv := hE.eventually_vanish hu hx hc hgap hzero
  obtain ⟨G⟩ := exists_maximalSystem hu.2 z
  have hE' : ∀ᶠ a in (I : Filter ℕ), ∀ p ∈ E a, p ∈ (G.prime a).asIdeal := by
    apply hE.eventually_all
    intro q hq hq'
    apply (G.low_iff hu.2 hq).mpr
    filter_upwards [hv] with a h
    rcases hq' a with h₁ | h₁
    · exact h _ h₁
    rw [h₁,map_zero]
  let q := fun k => rename i (A k) * X k - rename i (B k)
  have hq (k) : LowHeight I u (fun _ => q k) := by
    obtain ⟨p,hp⟩ := Chow.exists_algebraic_lift (ha k)
    obtain ⟨t,ht⟩ := Chow.exists_algebraic_lift (hb k)
    apply lowHeight_const hu.2
    have h := Chow.algebraic_map (rename i p * X k - rename i t)
    rw [_root_.map_sub,_root_.map_mul,map_rename,map_rename,map_X,hp,ht] at h
    exact h
  have hm (k) : ∀ᶠ a in (I : Filter ℕ), q k ∈ (G.prime a).asIdeal := by
    apply (G.low_iff hu.2 (hq k)).mpr
    filter_upwards [hr] with a h
    simpa only [q,eval_sub,eval_mul,eval_rename,eval_X,sub_eq_zero] using (h k).2
  filter_upwards [G.exact_onto i N hu.2,hE',Filter.eventually_all.mpr hm] with a ho hE hm
  filter_upwards [ho univ univ_mem] with w hw h v hv p hp
  obtain ⟨t,_,ht,he⟩ := hw h
  have heq : v = t := by
    funext k
    have h' := ht _ (hm k)
    simp only [q,eval_sub,eval_mul,eval_rename,eval_X,sub_eq_zero,he] at h'
    exact mul_left_cancel₀ (hv k).1 ((hv k).2.trans h'.symm)
  rw [heq]
  exact ht p (hE p hp)

end
end ZilberPink.Precision
