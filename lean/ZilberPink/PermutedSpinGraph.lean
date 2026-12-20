import ZilberPink.PermutedSpinJoint
import ZilberPink.PermutedSpinRestriction

/-!
# Algebraic graphs for matches on one moving summand

Genericity on the square forces an intertwiner to persist while
one point stays fixed. A moving ternary summand rules this out,
even if no other summands have matching Hodge structures.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
variable {a : Fin 3 → ℤ} {H : ℂ → Mat 3} {v : ℂ → Vec 3} {s t x : ℂ}
variable {L : Block r} {R : RationalChange 3}

theorem not_max (hw : W.weight = 0) (ht : ∀ᶠ t' in 𝓝 t, L.Good W i a H v t')
    (hs : L.Good W i a H v s) (he : Isom L.Q R) (hm : rayMatch v R.l t s) :
    (paired W hw).dimPointLie ⟨line P t,line P s⟩ ≠ (paired W hw).data.g (whole _) := by
  intro hmax
  have h := ht.self_of_nhds
  have hg := pair_germ W hw h.2.1 hs.2.1 hmax (L.rational_extend R) (h.match_tori hs he hm)
  apply not_fixed h.2.2.2
  filter_upwards [ht,(line_curve P).near h.1 hg] with y hy hg
  have hv := hy.restricts hs (hg.2.maps_step (W.polarized _ _ hy.2.1).basis (W.polarized _ _ hs.2.1).basis 1)
  rw [L.l_extend] at hv
  simpa only [rayMatch,R.vl,one_mulVec] using (hv.reverse hy.2.2.2.nonzero).mul hm

theorem countable_nonmaximal {A : ModelObj} (V : Variation A.M r) :
    ∃ S : Set (Subvariety A.X), S.Countable ∧ whole A.X ∉ S ∧
      ∀ x, V.dimPointLie x ≠ V.data.g (whole A.X) → x ∈ locus S := by
  letI := A.M.t1
  let S := {C ∈ V.data.special | C ≠ whole A.X}
  have hc : S.Countable := (V.countable_special_smooth A.smooth (V.closedTransported A.smooth)).mono
    (fun _ hx => hx.1)
  refine ⟨S,hc,fun h => h.2 rfl,fun x hn => ?_⟩
  obtain ⟨C,hC,hx,hg⟩ := V.exists_special_above A.smooth.1 (point x)
  obtain ⟨z,hz,he⟩ := (V.group_isGreatest (point x)).1
  have hz' : z = x := hz
  rw [hz'] at he
  have hne : C ≠ whole A.X := fun h => hn (he.trans (hg.symm.trans (congrArg V.data.g h)))
  exact mem_iUnion₂.mpr ⟨C,⟨hC,hne⟩,hx (mem_singleton x)⟩

open MvPolynomial

theorem equation_of_match (hw : W.weight = 0) (he : Isom L.Q R) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x)
    (h : ∀ᶠ t in 𝓝 x, L.Good W i a H v t ∧ L.Good W i a H v (f t) ∧ rayMatch v R.l t (f t)) :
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
end ZilberPink.Fuchsian.SpinSquare.Permuted
