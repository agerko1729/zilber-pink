import ZilberPink.PermutedSpinDefs
import ZilberPink.SpinInnerGraph
import ZilberPink.SpinInnerRatio

/-! The moving highest line of a ternary direct summand. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3} {v : ℂ → Vec 3} {x : ℂ}

theorem highest_multiple (hB : Polarized 0 a Q B) (hs : Shape a) {v u : Vec 3}
    (hn : v ≠ 0) (hv : v ∈ piece a B 1) (hu : u ∈ step a B 1) : ∃ c : ℂ, u = c • v := by
  obtain ⟨J⟩ := Rotation.exists_indices hB hs
  obtain ⟨hi,hj,hk⟩ := J.top hB.basis hn hv
  have hz := (FiniteMonodromy.mem_columns hB.basis _ _).mp hu
  refine ⟨Rotation.component B J.i u / Rotation.component B J.i v,J.ext_vec hB.basis ?_ ?_ ?_⟩
  · rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hi]
  · rw [map_smul,hj,smul_zero]
    exact hz J.j (by simp [J.hj])
  rw [map_smul,hk,smul_zero]
  exact hz J.k (by simp [J.hk])

theorem not_fixed (h : MovingRay a Q B v x) : ¬ ∀ᶠ t in 𝓝 x, ∃ c : ℂ, v x = c • v t := by
  obtain ⟨K,_,hK,_,hk⟩ := exists_coordinate h.polarized h.shape h.analytic h.nonzero h.highest h.moving h.null
  intro hf
  have ht : Tendsto (fun t => (t,v x)) (𝓝 x) (𝓝 (x,v x)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  obtain ⟨t,⟨c,hc⟩,hh,hne⟩ := ((hf.filter_mono nhdsWithin_le_nhds).and
    (((ht.eventually hk).filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ t in 𝓝[≠] x,t ≠ x from self_mem_nhdsWithin))).exists
  exact hne ((hh c hc).symm.trans hK)

theorem moving_near (h : MovingRay a Q B v x) : ∀ᶠ t in 𝓝 x, ∀ c : ℂ, deriv v t ≠ c • v t := by
  filter_upwards [eventually_nhdsWithin_iff.mp (moving_ray h.analytic h.nonzero (not_fixed h))] with t ht
  by_cases he : t = x
  · subst t;exact h.moving
  exact ht he

namespace Block
variable {L : Block r} {H : ℂ → Mat 3}

theorem Live.near (h : L.Live W i v x) : ∀ᶠ t in 𝓝 x, L.Live W i v t := by
  obtain ⟨a,H,hm,h⟩ := h
  filter_upwards [h.eventually_nhds,hm.analytic.eventually_analyticAt,moving_near hm,hm.null.eventually_nhds]
    with t ht ha hk hn
  obtain ⟨hb,hv,hp⟩ := ht.self_of_nhds
  exact ⟨a,H,⟨hb.1,hm.shape,ha,hv,hp,hk,hn⟩,ht⟩

def extend (L : Block r) (T : Mat 3) : Mat r := L.proj.sectionMap * T * L.proj.q

theorem rational_extend (L : Block r) (R : RationalChange 3) (σ : ℂ ≃+* ℂ) :
    (L.extend R.l).map σ = L.extend R.l := by
  simp only [extend,Matrix.map_mul,L.proj.rational_q,L.proj.rational_section,R.map_l_aut]

theorem atFrame.intertwines {s t : ℂ} {R : RationalChange 3} (he : Isom L.Q R)
    (ht : L.atFrame W i a (H t) t) (hu : L.atFrame W i a (H s) s) (hs : Shape a)
    (hv : v t ≠ 0) (hp : v t ∈ piece a (H t) 1) (hq : v s ∈ piece a (H s) 1)
    (hm : rayMatch v R.l t s) :
    WeightZeroMap (L.extend R.l) W.label (W.H i (line P t)) W.label (W.H i (line P s)) := by
  obtain ⟨c,hc⟩ := hm
  have hq' : R.l.mulVec (v t) ∈ piece a (H s) 1 := by
    rw [hc]
    exact FiniteMonodromy.columns_smul hq _
  intro z hz
  have hR := he.torus ht.1 hu.1 hs hv hp hq' z
  have hr : R.l * torusOperator 0 a (H t) z = torusOperator 0 a (H s) z * R.l := by
    rw [←hR,RationalChange.act,mul_assoc,R.vl,mul_one]
  rw [extend,Matrix.mul_assoc,ht.2.1 z hz,← Matrix.mul_assoc,Matrix.mul_assoc L.proj.sectionMap,hr,
    ← Matrix.mul_assoc L.proj.sectionMap,hu.2.2 z hz,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

end Block
end
end ZilberPink.Fuchsian.SpinSquare.Permuted
