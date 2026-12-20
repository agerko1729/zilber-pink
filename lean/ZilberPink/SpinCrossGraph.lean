import ZilberPink.SpinCrossRay
import ZilberPink.SpinCrossJoint
import ZilberPink.SpinJetActive
import ZilberPink.PermutedSpinGraph

/-! The graph of a rational similitude of two moving period lines is algebraic locally. -/

namespace ZilberPink.Fuchsian.SpinSquare.Cross

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P Q : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model Q) 3}
    {i : Space P} {k : Space Q} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

theorem not_max (hv : V.weight = 0) (hw : W.weight = 0)
    (ht : ∀ᶠ u in 𝓝 t, Active C i j u) (hs : Active C' k l s) (he : Similarity (V.Q i) (W.Q k) R)
    (hm : Match (highColumn j (C.C i)) (highColumn l (C'.C k)) R.l t s) :
    (paired V W hv hw).dimPointLie ⟨line P t,line Q s⟩ ≠ (paired V W hv hw).data.g (whole _) := by
  intro hmax
  have h := ht.self_of_nhds
  have hq (σ : ℂ ≃+* ℂ) : R.l.map σ = R.l := by
    ext u v
    obtain ⟨q,hq⟩ := R.l_rat u v
    simp [←hq]
  have hn : R.l.mulVec (highColumn j (C.C i) t) ∈ piece W.label (W.H k (line Q s)) 1 := by
    obtain ⟨c,hc⟩ := hm
    rw [hc]
    exact FiniteMonodromy.columns_smul hs.ray.highest c
  have he' : WeightZeroMap R.l V.label (V.H i (line P t)) W.label (W.H k (line Q s)) := by
    intro z _
    rw [←he.torus h.ray.polarized hs.ray.polarized h.ray.shape hs.ray.shape h.ray.nonzero h.ray.highest hn z,
      RationalChange.act,mul_assoc,R.vl,mul_one]
  have hg := pair_germ V W hv hw h.marked.2.1 hs.marked.2.1 hmax hq he'
  apply Permuted.not_fixed h.ray
  filter_upwards [ht,(line_curve P).near h.marked.1 hg] with u hu hg
  have hh := hg.2.maps_step hu.ray.polarized.basis hs.ray.polarized.basis 1 (piece_le_step le_rfl hu.ray.highest)
  have hr : Match (highColumn j (C.C i)) (highColumn l (C'.C k)) R.l u s :=
    Permuted.highest_multiple hs.ray.polarized hs.ray.shape hs.ray.nonzero hs.ray.highest hh
  simpa only [rayMatch,R.vl,one_mulVec] using (hr.reverse hu.ray.nonzero).compose hm

open MvPolynomial

theorem equation_of_match (hv : V.weight = 0) (hw : W.weight = 0)
    (he : Similarity (V.Q i) (W.Q k) R) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f x)
    (h : ∀ᶠ t in 𝓝 x, Active C i j t ∧ Active C' k l (f t) ∧
      Match (highColumn j (C.C i)) (highColumn l (C'.C k)) R.l t (f t)) :
    ∃ p : Plane.Poly, (∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0) ∧ ∃ᶠ t in 𝓝 x, eval ![t,f t] (pderiv 1 p) ≠ 0 := by
  let A := ThreePointOptima.base P
  obtain ⟨S,hS,hn,hm⟩ := Permuted.countable_nonmaximal (A:=A.product (ThreePointOptima.base Q)) (paired V W hv hw)
  have ha : AnalyticAt ℂ (fun t : ℂ => x+t) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun t : ℂ => x+t) (𝓝 0) (𝓝 x) := by simpa only [add_zero] using ha.continuousAt.tendsto
  have hh : ∀ᶠ t in 𝓝 0, ∃ z ∈ locus S, Plane.coords (P:=P) (Q:=Q) z = ![x+t,f (x+t)] := by
    filter_upwards [ht.eventually h.eventually_nhds] with t h'
    obtain ⟨h₁,h₂,h₃⟩ := h'.self_of_nhds
    have h'₀ := not_max hv hw (h'.mono fun _ hk => hk.1) h₂ he h₃
    exact ⟨⟨line P (x+t),line Q (f (x+t))⟩,hm _ h'₀,by simp only [Plane.coords,coord_line h₁.marked.1,coord_line h₂.marked.1]⟩
  have hg : AnalyticAt ℂ (fun t : ℂ => f (x+t)) 0 := (show AnalyticAt ℂ f (x+0) by simpa using hf).comp ha
  obtain ⟨p,hp,hz⟩ := Plane.equation (P:=P) (Q:=Q) hS hn hg hh
  obtain ⟨q,hq,hq'⟩ := Legendre.PlaneGraph.frequently_simple hp hz
  have hr : Tendsto (fun t : ℂ => t-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℂ => t-x) x by fun_prop).tendsto
  refine ⟨q,?_,fun h => hq' (ht.eventually h)⟩
  filter_upwards [hr.eventually hq] with t hu
  simpa only [add_sub_cancel] using hu

end
end ZilberPink.Fuchsian.SpinSquare.Cross
