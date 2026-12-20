import ZilberPink.SpinJetNeutral

/-!
# The local symmetry condition is invariant under rational isometries
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {A : ℂ → Mat r}

variable {Q Q' : Square 3 ℚ} {v v' : ℂ → Vec 3} {D D' : ℂ → Mat 3} {x : ℂ}

theorem Neutral.isometry (h : Neutral Q v D x) (e : RationalChange 3)
    (hi : ∀ s t, pairing Q' (e.l.mulVec s) (e.l.mulVec t) = pairing Q s t)
    (hv : v' =ᶠ[𝓝 x] fun t => e.l.mulVec (v t))
    (hd : D' =ᶠ[𝓝 x] fun t => e.act (D t)) : Neutral Q' v' D' x := by
  obtain ⟨U,hU,L,hL,hh⟩ := h
  have hc : Continuous e.reverse.act := by
    unfold RationalChange.act
    fun_prop
  refine ⟨{t | t ∈ U ∧ v' t = e.l.mulVec (v t) ∧ D' t = e.act (D t)},
    (show ∀ᶠ t in 𝓝 x, t ∈ U from hU).and (hv.and hd),e.reverse.act ⁻¹' L,?_,?_⟩
  · exact hc.continuousAt.preimage_mem_nhds (by rwa [e.reverse.act_one])
  rintro R hR hl t ⟨ht,hv₁,hd₁⟩ s ⟨hs,hv₂,hd₂⟩ ⟨c,hc⟩
  let T := e⁻¹*R*e
  have he : T.l = e.reverse.act R.l := rfl
  have he' : e.act T.l = R.l := by rw [he,e.act_reverse]
  have hf : Isom Q T := by
    intro u w
    rw [←hi,←hi,mulVec_mulVec,mulVec_mulVec]
    have hg : e.l*T.l = R.l*e.l := by
      change e.l*(e.v*R.l*e.l) = _
      rw [←mul_assoc,←mul_assoc,e.lv,one_mul]
    rw [hg,←mulVec_mulVec,←mulVec_mulVec,hR]
  have hm : T.l.mulVec (v t) = c • v s := by
    rw [hv₁,hv₂] at hc
    change (e.v*R.l*e.l).mulVec (v t) = _
    rw [←mulVec_mulVec,←mulVec_mulVec,hc,mulVec_smul,mulVec_mulVec,e.vl,one_mulVec]
  obtain ⟨z,hz⟩ := hh T hf (he.symm ▸ hl) t ht s hs ⟨c,hm⟩
  refine ⟨z,?_⟩
  unfold deltaAction at hz ⊢
  rw [hd₁,hd₂,←he',←e.act_mul,←e.act_mul]
  have hk (A B : Mat 3) : e.act A - e.act B = e.act (A-B) := by
    simp only [RationalChange.act,mul_sub,sub_mul]
  rw [hk,hz]
  simp [RationalChange.act]

end
end ZilberPink.Fuchsian.SpinSquare
