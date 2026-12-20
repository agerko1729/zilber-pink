import ZilberPink.HiggsGermMarking
import ZilberPink.HiggsGermConnection

/-!
# Infinitesimal rigidity of a horizontal filtration on a punctured line

The local condition is regularity in the ramified
logarithmic lattice, modulo filtration-preserving endomorphisms.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Matrix Set Filter HodgeMinors AffineLine PlaneVariation EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {P : Finset ℂ} {q : Pole P} {r : ℕ} {V : Variation (model P) r}

def TameAt (T : Space P → Mat r) (E : V.EndBasis (line P) q) : Prop :=
  ∃ G : ℂ → Mat r, AnalyticAt ℂ G 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), let x := line P (E.place t)
    T x - E.ramified t * G t * (E.ramified t)⁻¹ ∈ parabolic V.label (V.H x x)

private theorem pack_conj (A B : Mat r) : pack (A * B * A⁻¹) = (action A).mulVec (pack B) := by
  apply (unpackEquiv r).injective
  change unpack (pack (A * B * A⁻¹)) = unpack ((action A).mulVec (pack B))
  rw [action,unpack_mulVec,unpack_pack,unpack_pack]

theorem TameAt.estimate {T : Space P → Mat r} {E : V.EndBasis (line P) q} (h : TameAt T E) :
    EndEstimate V.endomorphisms (pack ∘ T) q := by
  obtain ⟨G,hG,h⟩ := h
  let u := fun t => pack (phase E.G.D.N (-logCoord t) * G t * phase E.G.D.N (logCoord t))
  refine ⟨E.G.D.m,E.G.k,E.x,action ∘ E.half,u,E.G.D.pos,E.G.bounds.ramified.pos,
    horizontal_end E.G.bounds.ramified.horizontal,slow_twist E.G.D.nilp hG,?_⟩
  filter_upwards [eventually_disk,h] with t ht h
  let y := line P (E.place t)
  obtain ⟨γ,hγ,hb⟩ := E.marker_path ht.1 ht.2.le
  have hd : (V.endomorphisms.transportedFrame γ).val = action (V.transportedFrame γ).val := by
    change (V.endomorphisms.transportChange γ).l * action (V.H y y) = action ((V.transportChange γ).l * V.H y y)
    rw [V.end_transport,action_mul]
  refine ⟨γ,hd.trans (congrArg action hb),?_⟩
  let Z := E.ramified t * G t * (E.ramified t)⁻¹
  have hu : (V.endomorphisms.transportChange γ).l.mulVec (pack Z) = u t := by
    rw [V.end_transport,hγ,show pack Z = _ from pack_conj _ _,mulVec_mulVec,← action_mul,E.marker_ramified ht.1 ht.2.le,
      ← pack_conj,inv_eq_right_inv (phase_neg_mul _ _)]
  have hv : pack (T y - Z) ∈ step (label V.label) (action (V.H y y)) 0 := by
    rw [step_iff (V.polarized _ _ (V.covers y)).basis,unpack_pack,endFiltration_zero]
    exact h
  change (V.endomorphisms.transportChange γ).l.mulVec (pack (T y)) - u t ∈
    step (label V.label) ((V.endomorphisms.transportChange γ).l * action (V.H y y)) 0
  rw [← hu,← mulVec_sub,step,columnSpace_mul]
  exact ⟨_,hv,rfl⟩

end
end ZilberPink.Coordinates.HiggsGerm

namespace ZilberPink.Fuchsian.Realization

open Coordinates AffineLine PlaneVariation HiggsGerm Set
open scoped Matrix.Norms.Frobenius

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {A F : ℂ → Mat r} (C : Realization V A)

theorem preserves_of_infinitesimal (hv : EndVanishing V)
    (hf : ∀ t ∉ P, DifferentiableAt ℂ F t)
    (he : ∀ x p, MapsTo (covariant A F (coord x)).mulVec (C.filtration x p) (C.filtration x (p-1)))
    (ht : ∀ q, TameAt (C.bettiEnd F) (V.endBasis (line_curve P) q)) :
    ∀ x p, MapsTo (F (coord x)).mulVec (C.filtration x p) (C.filtration x p) := by
  have ha : Above V.endomorphisms (C.fieldEnd F) 0 := (C.infinitesimal_fieldEnd hf he).vertical
    (fun _ hp => subpower_of_estimates (fun q => (ht q).estimate) hp) (fun p hp => hv p hp.ne)
  intro x
  simpa only [add_zero] using (C.mem_fieldEnd F x 0).mp (ha x)

end ZilberPink.Fuchsian.Realization
