import ZilberPink.ZLEquations

/-!
# Projecting a low locus to selected coordinates
-/

namespace ZilberPink.Precision

open Coordinates MvPolynomial Filter
open scoped Topology

variable {I J : Type} {l : Filter ℕ} {u : ℕ → ℕ}

theorem LowHeight.rename {p : ℕ → MvPolynomial I ℂ} (h : LowHeight l u p) (i : I ↪ J) :
    LowHeight l u (fun a => MvPolynomial.rename i (p a)) := by
  obtain ⟨D,d,b,hD,hd,hb,hh⟩ := h
  refine ⟨D,d,b,hD,hd,hb,?_⟩
  filter_upwards [hh] with a ha
  obtain ⟨K,hK,hF,σ,q,hr,hq,hc,he⟩ := ha
  letI := hK
  letI := hF
  refine ⟨K,hK,hF,σ,MvPolynomial.rename i q,hr,(totalDegree_rename_le _ _).trans hq,?_,by rw [he,map_rename]⟩
  intro s
  by_cases hs : (MvPolynomial.rename i q).coeff s = 0
  · rw [hs,Height.logHeight₁_zero]
    positivity
  obtain ⟨e,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hs
  rw [coeff_rename_mapDomain _ i.injective]
  exact hc e

namespace Locus

variable {n m : ℕ} {L : Ultrafilter ℕ} {g : ℝ} {x : ℕ → Vec n} {z : ℕ → Vec m}

theorem MaximalSystem.project (N : MaximalSystem L u x) (G : MaximalSystem L u z)
    (i : Fin n ↪ Fin m) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ j, Moderate L u g (fun a => x a j)) (hg : Gap L u g z)
    (hy : ∀ j, Negligible L u g (fun a => x a j - z a (i j))) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (z a), values (G.p a) w - values (G.p a) (z a) ∈ free G.s →
      ∀ j ∈ N.s, eval (w ∘ i) (N.p a j) = 0 := by
  have hj (j) (hj : j ∈ N.s) : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (z a),
      (∀ k ∈ G.s, eval w (G.p a k) = 0) → eval (w ∘ i) (N.p a j) = 0 := by
    let q := fun a => rename i (N.p a j)
    have hq := (N.system.low j).rename i
    have hv := ((N.system.low j).eval hu hm (w := fun a => z a ∘ i) hy).2
    have hn : Negligible L u g (fun a => eval (z a) (q a)) := by
      apply hv.neg.congr
      filter_upwards [N.system.zero] with a ha
      simp only [q,eval_rename,ha j hj,zero_sub,neg_neg]
    simpa only [q,eval_rename] using G.local_zero hu.2 q hq (hg q hq hn)
  filter_upwards [(eventually_all_finset N.s).mpr hj,G.system.zero] with a ha h₀
  filter_upwards [(eventually_all_finset N.s).mpr ha] with w hw hv j hj
  apply hw j hj
  exact fun k hk => (sub_eq_zero.mp (hv k hk)).trans (h₀ k hk)

end Locus
end ZilberPink.Precision
