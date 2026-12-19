import ZilberPink.ClusterOrbit
import ZilberPink.InertOrbit

/-!
# Prescribed nearby lifts for a common prime of reduction
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation Plane

def Cover (T : Datum) (p : ℂ → Polynomial ℂ) : Prop :=
  (∃ (F : Polynomial (Polynomial (𝓞 T.E))) (d : ℕ),
    (Ramification T.P F d ∨ Inert T.P F d ∨ PrimeFiber T.P F d) ∧ p = fiber (base T.E) F) ∨
    ∃ f, Ramified T.P f ∧ p = fun z => view (embed f) - C z

variable {m N : ℕ} {z : ℂ} {S : Finset ℂ} {H K D : ℝ}

theorem ConjugateSet.plane {E : CoeffField} (h : ConjugateSet E m N S) (hz : z ∈ S)
    {A : Type} [CommRing A] (φ : A →+* E) (Q : Polynomial (Polynomial A))
    (hm : (fiber ((algebraMap E ℂ).comp φ) Q z).Monic)
    (ht : Transitive E z (fiber ((algebraMap E ℂ).comp φ) Q z))
    (hH : 0 ≤ H) (hK : (Module.finrank ℚ E:ℝ)*m*H ≤ K) :
    Packets E z S H K (fiber ((algebraMap E ℂ).comp φ) Q) := by
  refine h.packets hz ?_ ?_ hm ht hH hK
  · intro τ hτ
    rw [fiber_map,show τ.toRingHom.comp ((algebraMap E ℂ).comp φ) = (algebraMap E ℂ).comp φ from
      RingHom.ext (fun a => hτ (φ a))]
    rfl
  intro J hJ he hz
  let t : J := ⟨z,hz⟩
  let ψ := (IntermediateField.inclusion he).toRingHom.comp φ
  exact ⟨fiber ψ Q t,fiber_map ψ (algebraMap J ℂ) Q t⟩

theorem ConjugateSet.cover {T : Datum} (h : ConjugateSet T.E m N S) (hz : z ∈ S)
    (hs : Source T.P T.k (m*N) z D) (hd : 2 ≤ m*N)
    (hH : 0 ≤ H) (hK : (Module.finrank ℚ T.E:ℝ)*m*H ≤ K)
    {p : ℂ → Polynomial ℂ} (hp : Cover T p) : Packets T.E z S H K p := by
  rcases hp with ⟨Q,d,hp,rfl⟩|⟨f,hf,rfl⟩
  · rcases hp with hp|hp|hp <;>
      exact h.plane hz (algebraMap (𝓞 T.E) T.E) Q (hp.degree z).1
        (hp.orbit hs T.prime T.mem hd T.pos).2 hH hK
  obtain ⟨c,q,hc,hc',hq,_,hz'⟩ := hs
  have hi : Irreducible ((embed (perturb (m*N) c T.k q)).comp (embed f)) := by
    simpa only [map_comp] using perturb_irreducible hq T.prime hd hc hc' T.mem hf
  have ht : Transitive T.E z (view (embed f) - C z) := by
    intro a b ha hb
    rw [eval_sub,eval_C,sub_eq_zero] at ha hb
    exact cover_fiber hi hz' ha hb
  have hm : (view (embed f)).Monic := (hf.1.map _).map _
  have hd' : (C z).natDegree < (view (embed f)).natDegree := by
    rw [natDegree_C,view_embed,hf.1.natDegree_map]; exact hf.2.1
  refine h.packets hz ?_ ?_ (hm.sub_of_left (degree_lt_degree hd')) ht hH hK
  · intro τ hτ
    change (view (embed f) - C z).map τ.toRingHom = _
    rw [Polynomial.map_sub,Polynomial.map_C,view,Polynomial.map_map,
      show τ.toRingHom.comp (algebraMap T.E ℂ) = algebraMap T.E ℂ from RingHom.ext hτ]
    rfl
  intro J hJ he hz
  let t : J := ⟨z,hz⟩
  refine ⟨(embed f).map (IntermediateField.inclusion he).toRingHom-C t,?_⟩
  rw [view,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_map]
  rfl

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
