import ZilberPink.SpinPinInner
import ZilberPink.SpinRotateCoordinate

/-! Constancy modulo scalars along rational matches gives a projectively compatible correction. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3} {x : ℂ} {v : ℂ → Vec 3} {D : ℂ → Mat 3}

theorem exists_neutral (hB : Polarized 0 a Q B) (hs : Shape a) (hv : AnalyticAt ℂ v x)
    (hn : v x ≠ 0) (hp : v x ∈ piece a B 1) (hm : ∀ c : ℂ, deriv v x ≠ c • v x)
    (he : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0)
    (hc : ∃ U ∈ 𝓝 x, ∃ L ∈ 𝓝 (1:Mat 3), ∀ R : RationalChange 3, Isom Q R → R.l ∈ L →
      ∀ t ∈ U, ∀ s ∈ U, ∀ y ∈ U, ∀ z ∈ U, rayMatch v R.l t s → rayMatch v R.l y z →
      ∃ c : ℂ, deltaAction D R.l t s - deltaAction D R.l y z = c • R.l) :
    ∃ E : Mat 3, Neutral Q v (fun t => D t - E) x := by
  obtain ⟨U,hU,L,hL,hc⟩ := hc
  obtain ⟨K,hK,h₀,hr,_⟩ := exists_coordinate hB hs hv hn hp hm he
  let f := fun T : Mat 3 => T.mulVec (v x)
  have ht : Tendsto f (𝓝 1) (𝓝 (v x)) := by
    have h : Continuous f := continuous_id.matrix_mulVec continuous_const
    simpa [f] using h.tendsto 1
  have hk : Tendsto K (𝓝 (v x)) (𝓝 x) := by simpa only [h₀] using hK.continuousAt.tendsto
  let W := {T | K (f T) ∈ U ∧ (pairing Q (f T) (f T) = 0 → ∃ c : ℂ, f T = c • v (K (f T)))}
  have hW : W ∈ 𝓝 (1:Mat 3) := ht.eventually ((hk.eventually hU).and hr)
  let g := fun R : RationalChange 3 => K (f R.l)
  have hg (R : RationalChange 3) (hR : Isom Q R) (hl : R.l ∈ L ∩ W) : g R ∈ U ∧ rayMatch v R.l x (g R) :=
    ⟨hl.2.1,hl.2.2 ((hR _ _).trans he.self_of_nhds)⟩
  let P : Pin.Patch Q v D x :=
    { U := U, L := L ∩ W, near_x := hU, near_one := inter_mem hL hW, nonzero := hn
      anchor := g, reach := hg
      value := fun R hR hl t ht s hs hts => Pin.clean_eq
        (hc R hR hl.1 t ht s hs x (mem_of_mem_nhds hU) (g R) (hg R hR hl).1 hts (hg R hR hl).2) }
  exact P.inner hB hs hv hp hm he

end
end ZilberPink.Fuchsian.SpinSquare
