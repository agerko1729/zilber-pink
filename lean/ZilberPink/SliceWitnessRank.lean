import ZilberPink.AAPDimension
import ZilberPink.OrbitComponentOpen
import ZilberPink.AASIsolated

/-!
# Positive-dimensional fibers survive arithmetic recentering
-/

namespace ZilberPink.Precision.Locus

open Set Filter Function Coordinates PrimeChart MvPolynomial Separation Module ComplexGerms
open scoped Topology

variable {d n k l : ℕ} {x : Vec n} (i : Fin d ↪ Fin n)

theorem frequently_in_fiber {U : Set (Vec n)} {V : Set (Vec d)} (hu : RegularAt U x k)
    (hv : RegularAt V (x ∘ i) l) (hm : ∀ᶠ y in 𝓝 x, y ∈ U → y ∘ i ∈ V) (hlt : l < k) :
    ∃ᶠ y in 𝓝 x, y ∈ U ∧ y ∘ i = x ∘ i ∧ y ≠ x := by
  by_contra h
  obtain ⟨p,q,hp,_,h₀,hq,_⟩ := hu
  obtain ⟨s,t,_,ht,_,_,hs⟩ := hv
  let F := selectMap i ∘ p
  have hf : AnalyticAt ℂ F 0 := ((selectMap i).analyticAt _).comp hp
  have h₁ : F 0 = x ∘ i := congrArg (selectMap i) h₀
  have h₂ : Tendsto F (𝓝 0) (𝓝 (x ∘ i)) := h₁ ▸ hf.continuousAt.tendsto
  have h₃ : Tendsto p (𝓝 0) (𝓝 x) := h₀ ▸ hp.continuousAt.tendsto
  apply hlt.not_ge
  apply dim_le_of_isolated_fiber (ht.comp_of_eq hf h₁)
  filter_upwards [hq,h₂.eventually hs,h₃.eventually hm,h₃.eventually (not_frequently.mp h)] with y hy hs' hm' hn he
  have he' : F y = x ∘ i := (hs' (hm' hy.1)).symm.trans
    ((congrArg s (he.trans (congrArg t h₁))).trans (hs.self_of_nhds (hm.self_of_nhds (h₀ ▸ hq.self_of_nhds.1))))
  have hp' : p y = x := not_not.mp fun h => hn ⟨hy.1,he',h⟩
  exact hy.2.symm.trans ((congrArg q (hp'.trans h₀.symm)).trans hq.self_of_nhds.2)

namespace MaximalSystem

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {w : ℕ → Vec n} (N : MaximalSystem I u w)
    (R : MaximalSystem I u (fun a => w a ∘ i))

theorem projection_drop (hu : Tendsto u (I : Filter ℕ) atTop)
    (hr : ∀ᶠ a in (I : Filter ℕ),
      ∃ v ∈ zariskiTangent (N.prime a) (w a), v ≠ 0 ∧ v ∘ i = 0) : dimension R.s < dimension N.s := by
  obtain ⟨a,he,hn,ht,v,hv,hne,hzero⟩ :=
    ((N.exact_tangent_projection i R hu).and (N.system.zero.and (R.system.zero.and hr))).exists
  let A := (selectMap i).toLinearMap.domRestrict (zariskiTangent (N.prime a) (w a))
  let t : A.ker := ⟨⟨v,hv⟩,hzero⟩
  haveI : Nontrivial A.ker := ⟨⟨t,0,fun he => hne (congrArg (fun s : A.ker => s.val.val) he)⟩⟩
  have hpos : 0 < finrank ℂ A.ker := Module.finrank_pos (R := ℂ) (M := A.ker)
  have h : finrank ℂ A.range = dimension R.s := by
    rw [show A.range = _ from LinearMap.range_domRestrict ..,he]
    exact (R.chart a).finrank_zariskiTangent ht
  have he := A.finrank_range_add_finrank_ker.trans ((N.chart a).finrank_zariskiTangent hn)
  omega

theorem fibers_of_projection_drop (hu : Tendsto u (I : Filter ℕ) atTop) (hlt : dimension R.s < dimension N.s) :
    ∀ᶠ a in (I : Filter ℕ), ∀ z ∈ (N.chart a).regularOpen 1, eval (z ∘ i) (jac (R.p a)).det ≠ 0 →
      ∃ᶠ y in 𝓝 z, y ∈ PrimeChart.locus (N.prime a) ∧ y ∘ i = z ∘ i ∧ y ≠ z := by
  filter_upwards [R.exact_projection_mem N i hu (.of_forall fun _ => rfl),N.system.zero,R.system.zero] with a hp hn hr z hz he
  have hv (v) (h : v ∈ (N.chart a).regularOpen 1) (hd : eval (v ∘ i) (jac (R.p a)).det ≠ 0) :
      v ∘ i ∈ (R.chart a).regularOpen 1 :=
    ⟨fun p h' => (eval_rename i v p).symm.trans (h.1 _ (hp p h')),by simpa only [mul_one] using hd⟩
  have hm : ∀ᶠ y in 𝓝 z, y ∈ (N.chart a).regularOpen 1 → y ∘ i ∈ (R.chart a).regularOpen 1 := by
    have hc := (continuous_eval (jac (R.p a)).det).comp (selectMap i).continuous
    exact (hc.continuousAt.eventually_ne he).mono fun y h h' => hv y h' h
  exact (frequently_in_fiber i ((N.chart a).regularAt_open 1 hn hz)
    ((R.chart a).regularAt_open 1 hr (hv z hz he)) hm hlt).mono fun y h => ⟨h.1.1,h.2⟩

end MaximalSystem
end ZilberPink.Precision.Locus
