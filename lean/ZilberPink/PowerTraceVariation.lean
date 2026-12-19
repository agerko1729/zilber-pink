import ZilberPink.PowerTraceDense
import ZilberPink.PowerTraceAlgebra
import ZilberPink.TannakianTransport
import ZilberPink.AACAlphabet

/-!
# Finite arithmetic orbits from ordinary joint monodromy identities for a power
-/

namespace ZilberPink.Coordinates.Variation

open Set Trace Tannakian Arithmetic
noncomputable section

variable {X I B : Type} [TopologicalSpace X] {n s : ℕ} {r : I → ℕ} {M : ProjectiveModel X n}
    (V : ∀ i, Variation M (r i)) (W : Variation M s) {x : X} {m : ℕ}

theorem dyadic_power_mem
    (h : powerTrace m (W.piMatrices (M.point x)) ∈ joint (fun i => (V i).piMatrices (M.point x))) :
    powerTrace m (W.dyadicPi x) ∈ joint (fun i => (V i).dyadicPi x) := by
  let v := fun j : Σ i, Tannakian.Index (r i) => entry ((V j.1).integerPiMatrices x) j.2
  let w := fun g => (W.integerPiMatrices x (g^m)).trace
  have hc : Continuous (powerTrace m (W.dyadicPi x)) := (W.continuous_matrixTrace x).comp (continuous_pow m)
  have hw : powerTrace m (W.dyadicPi x) ∘ eta (M.Loops x) = castFun ℚ_[2] w := by
    funext g
    change matrixTrace (W.dyadicPi x) ((eta _ g)^m) = _
    rw [← map_pow]
    exact congrFun (W.matrixTrace_eta x) (g^m)
  have hw' : castFun ℂ w = powerTrace m (W.piMatrices (M.point x)) :=
    funext fun g => congrFun (W.castFun_trace x) (g^m)
  apply completed_of_complex (fun j : Σ i, Tannakian.Index (r i) => entry ((V j.1).dyadicPi x) j.2)
    (fun j => (V j.1).continuous_entry x j.2) hc v w (fun j => (V j.1).entry_eta x j.2) hw
  simp only [hw',v,castFun_entry]
  exact h

variable [IrreducibleSpace X] (hs : M.Smooth) {α : B → MulAut (M.LoopCompletion x)}
    (ha : ∀ b, Continuous (α b))

include hs ha in
theorem finite_dyadic_iff_power (hm : 0 < m) :
    (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite ↔
    (Submodule.span ℚ_[2] (traceOrbit α (powerTrace m (W.dyadicPi x)))).FG := by
  obtain ⟨S,hS,hg⟩ := M.finite_alphabet hs (M.point x)
  refine ⟨fun h => Submodule.fg_span ?_, fun h => finite_traceOrbit_of_power α ha _ (W.continuous_matrixTrace x)
    hm h hS hg⟩
  refine (h.image (fun χ => fun g => χ (g^m))).subset ?_
  rintro _ ⟨b,rfl⟩
  refine ⟨_,mem_range_self b,funext fun g => ?_⟩
  change matrixTrace (W.dyadicPi x) (α b (g^m)) = _
  rw [map_pow]
  rfl

include hs ha in
theorem finite_dyadic_of_joint_power (hm : 0 < m)
    (hv : ∀ i, (traceOrbit α (matrixTrace ((V i).dyadicPi x))).Finite)
    (h : powerTrace m (W.piMatrices (M.point x)) ∈ joint (fun i => (V i).piMatrices (M.point x))) :
    (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite := by
  apply (W.finite_dyadic_iff_power hs ha hm).mpr
  refine fg_orbit_adjoin α ?_ (dyadic_power_mem V W h)
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact fg_orbit_entry α _ ((V i).dyadicPi_separates x hs) (hv i) j

end
end ZilberPink.Coordinates.Variation
