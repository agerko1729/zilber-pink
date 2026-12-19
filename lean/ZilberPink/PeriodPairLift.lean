import ZilberPink.PeriodPairApproach
import ZilberPink.PeriodCorner

/-!
# Lifting a moving pair to a generic holomorphic chart on a fixed face
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {e : ℕ} {F : Ultrafilter (Vec n)} {I : Set (Fin n)}
  {s : Vec n → Vec e} {y : Vec e}

theorem lift_pair (hf : (F : Filter _) ≤ 𝓝[box I] 0) (hs : Tendsto s (F : Filter _) (𝓝 y)) :
    ∃ (d : ℕ) (a : Vec d → Vec n) (b : Vec d → Vec e) (L : Ultrafilter (Vec d)) (J : Set (Fin e)),
      AnalyticAt ℂ a 0 ∧ AnalyticAt ℂ b 0 ∧ a 0 = 0 ∧ b 0 = y ∧ (L : Filter _) ≤ generic (0 : Vec d) ∧
      Filter.map a (L : Filter _) = F ∧ (∀ᶠ t in (L : Filter _), b t = s (a t)) ∧
      ∀ᶠ t in 𝓝[torus d] 0, a t ∈ box I ∧ ∀ i, b t i = 0 ↔ i ∈ J := by
  let w := fun u => Fin.append u (s u)
  let G := F.map w
  have hG : (G : Filter _) ≤ 𝓝 (Fin.append (0 : Vec n) y) := by
    change Tendsto w (F : Filter _) _
    apply tendsto_pi_nhds.mpr
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa only [w,Fin.append_left] using
        ((continuous_apply i).tendsto (0 : Vec n)).mono_left (hf.trans nhdsWithin_le_nhds)
    simpa only [w,Fin.append_right,comp_def] using ((continuous_apply i).tendsto y).comp hs
  obtain ⟨d,v,L,hv,h₀,hL,hm,hh⟩ := generic_coordinates hG
  let q := fun (z : Vec (n+e)) i => z (Fin.castAdd e i)
  let p := fun (z : Vec (n+e)) i => z (Fin.natAdd n i)
  let a := q ∘ v
  let b := p ∘ v
  let J := {i | {z : Vec (n+e) | p z i = 0} ∈ G}
  have hq (u : Vec n) : q (w u) = u := funext fun _ => Fin.append_left ..
  have hp (u : Vec n) : p (w u) = s u := funext fun _ => Fin.append_right ..
  have ha : AnalyticAt ℂ a 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hv (Fin.castAdd e i)
  have ha₀ : a 0 = 0 := by change q (v 0) = 0;rw [h₀];exact funext fun _ => Fin.append_left ..
  have hb : AnalyticAt ℂ b 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hv (Fin.natAdd n i)
  have hb₀ : b 0 = y := by change p (v 0) = y;rw [h₀];exact funext fun _ => Fin.append_right ..
  refine ⟨d,a,b,L,J,ha,hb,ha₀,hb₀,hL,?_,?_,?_⟩
  · rw [show a = q ∘ v from rfl,← Filter.map_map,hm,show ↑G = Filter.map w (F : Filter _) from rfl,
      Filter.map_map,show q ∘ w = id from funext hq,Filter.map_id]
  · change ∀ᶠ z in Filter.map v (L : Filter _), p z = s (q z)
    rw [hm]
    change ∀ᶠ u in (F : Filter _), p (w u) = s (q (w u))
    exact Eventually.of_forall fun u => by rw [hp,hq]
  have ht : Tendsto a (𝓝[torus d] 0) (𝓝 0) := by
    simpa only [ha₀] using ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one),hh] with t ht hh
  refine ⟨⟨ht,fun i hi he => ?_⟩,fun i => hh (Fin.natAdd n i)⟩
  have h' := (hh (Fin.castAdd e i)).mp he
  change ∀ᶠ u in (F : Filter _), q (w u) i = 0 at h'
  obtain ⟨u,hu,hui⟩ := (h'.and (hf self_mem_nhdsWithin)).exists
  exact hui.2 i hi (by rwa [hq] at hu)

end ArcResolution
end
end ZilberPink.Coordinates
