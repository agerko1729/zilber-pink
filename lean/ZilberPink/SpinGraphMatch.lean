import ZilberPink.SpinGraphTransfer
import ZilberPink.SpinGraphPlane
import ZilberPink.SpinGraphCover
import ZilberPink.BelyiCriterion
import ZilberPink.MKAdjoint

/-!
# Matching a moving conic with the Legendre variation
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open Filter AffineLine ThreePointOptima Legendre
open scoped Topology

variable {P : Finset ℂ} {V : Variation (model P) 3}

theorem equation_of_axis (hw : V.weight = 0) (hs : Shape V.label) (hp : 0 < V.data.p (whole (Space P)))
    {i : Space P} {e : RationalChange 3} (he : SplitForm (e.pushPairing (V.Q i))) {j : Space twice}
    {x : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ t in 𝓝 0, ∃ (u : Space P) (v : Space twice), coord u = x+t ∧ coord v = f t ∧
      u ∈ V.patch i ∧ v ∈ usual.charts.patch j ∧ axis (usual.charts.value j v) ∈ piece V.label (e.l * V.H i u) 1) :
    ∃ p : Plane.Poly, p ≠ 0 ∧ ∀ᶠ t in 𝓝 0, MvPolynomial.eval ![x+t,f t] p = 0 := by
  let L : WeightedVariation (ThreePointOptima.base P).M 0 := ⟨3,V,hw⟩
  let R : WeightedVariation (ThreePointOptima.base twice).M 0 := ⟨2*2,usual.variation.endomorphisms,rfl⟩
  have hn : (1/2:ℂ) ∉ twice := by norm_num [twice]
  let b := AffineLine.of (1/2) hn
  obtain ⟨a,_,ha⟩ := (V.domain_isGreatest (whole (Space P))).1
  obtain ⟨_,_,_,hb⟩ := usual.variation.representation_endomorphisms b
  have hh : R.V.pointOrbitRank b < L.V.pointOrbitRank a :=
    ((hb.self.pointOrbitRank_le (A:=ThreePointOptima.base twice)).trans_eq (usual_orbitRank_half hn)).trans_lt
      ((hp.trans_le (V.period_le_domain _)).trans_eq ha.symm)
  obtain ⟨S,hS,hn,hm⟩ := L.countable_cover_orbitMatch R hh
  apply Plane.equation (P:=P) (Q:=twice) hS hn hf
  filter_upwards [h] with t ht
  obtain ⟨u,v,hu,hv,hi,hj,hv'⟩ := ht
  have hr : L.OrbitMatch R u v := by
    apply L.orbitMatch_marked_tensor R TensorExpr.standard (embedding e) hi hj
    intro z hz
    have hB := V.polarized i u hi
    rw [hw] at hB
    change (embedding e).Intertwines _ (torusOperator V.weight V.label (V.H i u) z)
    rw [hw]
    exact he.intertwines hB hs (usual.charts.pos j v hj) hv' hz
  exact ⟨⟨u,v⟩,hm u v hr,by simp only [Plane.coords,hu,hv]⟩

end
end ZilberPink.Fuchsian.SpinSquare
