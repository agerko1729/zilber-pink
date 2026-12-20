import ZilberPink.SpinBiMap

/-!
# An algebraic relation on a mixed branch in a product of two punctured lines
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix Infinitesimal
open scoped Matrix.Norms.Frobenius
variable {δ : ArithmeticDerivation} {x : ℂ} {F : ℂ → Mat r} {N : Mat r} {n : ℕ}

open AffineLine PlaneVariation
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
    {a b : Fin 3 → ℤ} {H H' : ℂ → Mat 3} {v w : ℂ → Vec 3} {s t : ℂ} {R : RationalChange 3}
    {L T : Block r}

theorem not_max (hw : W.weight = 0) (ht : ∀ᶠ t' in 𝓝 t, L.Good W i a H v t')
    (hs : T.Good W i b H' w s) (he : Cross.Similarity L.Q T.Q R) (hm : Cross.Match v w R.l t s) :
    (paired W hw).dimPointLie ⟨line P t,line P s⟩ ≠ (paired W hw).data.g (whole _) := by
  intro hmax
  have h := ht.self_of_nhds
  have hg := pair_germ W hw h.2.1 hs.2.1 hmax (rational L T R) (intertwines h hs he hm)
  apply not_fixed h.2.2.2
  filter_upwards [ht,(line_curve P).near h.1 hg] with y hy hg
  have hv := restricts hy hs (hg.2.maps_step (W.polarized _ _ hy.2.1).basis (W.polarized _ _ hs.2.1).basis 1)
  rw [restrict_insert] at hv
  simpa only [rayMatch,R.vl,one_mulVec] using (hv.reverse hy.2.2.2.nonzero).compose hm

open MvPolynomial

theorem equation (hw : W.weight = 0) (he : Cross.Similarity L.Q T.Q R) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x)
    (h : ∀ᶠ t in 𝓝 x, L.Good W i a H v t ∧ T.Good W i b H' w (f t) ∧ Cross.Match v w R.l t (f t)) :
    ∃ p : Plane.Poly, (∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0) ∧ ∃ᶠ t in 𝓝 x, eval ![t,f t] (pderiv 1 p) ≠ 0 := by
  let A := ThreePointOptima.base P
  obtain ⟨S,hS,hn,hm⟩ := countable_nonmaximal (A:=A.product A) (paired W hw)
  have ha : AnalyticAt ℂ (fun t : ℂ => x+t) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun t : ℂ => x+t) (𝓝 0) (𝓝 x) := by simpa only [add_zero] using ha.continuousAt.tendsto
  have hh : ∀ᶠ t in 𝓝 0, ∃ z ∈ locus S, Plane.coords (P:=P) (Q:=P) z = ![x+t,f (x+t)] := by
    filter_upwards [ht.eventually h.eventually_nhds] with t h'
    obtain ⟨h₁,h₂,h₃⟩ := h'.self_of_nhds
    have hv := not_max hw (h'.mono fun _ hk => hk.1) h₂ he h₃
    exact ⟨⟨line P (x+t),line P (f (x+t))⟩,hm _ hv,by simp only [Plane.coords,coord_line h₁.1,coord_line h₂.1]⟩
  have hg : AnalyticAt ℂ (fun t : ℂ => f (x+t)) 0 := (show AnalyticAt ℂ f (x+0) by simpa using hf).comp ha
  obtain ⟨p,hp,hz⟩ := Plane.equation (P:=P) (Q:=P) hS hn hg hh
  obtain ⟨q,hq,hq'⟩ := Legendre.PlaneGraph.frequently_simple hp hz
  have hr : Tendsto (fun t : ℂ => t-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℂ => t-x) x by fun_prop).tendsto
  refine ⟨q,?_,fun h => hq' (ht.eventually h)⟩
  filter_upwards [hr.eventually hq] with t hu
  simpa only [add_sub_cancel] using hu
end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks
