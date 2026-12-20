import ZilberPink.PunctureMarksPresentation

/-!
# From a single intertwiner on a generating set to integrality of all returns
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

open GaugeFamily

theorem integral_of_intertwiner {D : Finset ℂ} {A : ℂ → Mat r} {L M : Mat r}
    (hm : MovingTests D x S) (ha : AnalyticOnNhd ℂ A (punctured D)) (hL : L.det ≠ 0) (hM : M.det ≠ 0)
    (h : ∀ γ ∈ S, returnMatrix A γ L * M = M * V.loopMatrices (AffineLine.classicalLine P) x (.fromPath (.mk γ))) :
    IntegralSystem D A x.val (L*M) := by
  have hh : RealizedFamily.Matches V x S A (L*M) := by
    intro γ hγ
    have ht : ∀ t, AnalyticAt ℂ A (γ t).val := by
      obtain ⟨z,f,_,_,he⟩ := hm
      intro t
      rw [← he γ hγ t]
      exact ha _ (f γ t).property
    rw [returnMatrix_mul ht _ _ hM,mul_assoc,h γ hγ,← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),one_mul]
  intro T hT
  obtain ⟨g,hg,he⟩ := hh.returns hm ha (by rw [det_mul];exact mul_ne_zero hL hM) _ hT
  exact ⟨g,group_integral V x _ hg,he⟩

theorem nearby_frames {y : Vec (h+r*r)} {U : Set (Vec (h+r*r))} (hU : U ∈ 𝓝 y) :
    ∃ W ∈ 𝓝 (1 : Mat r), ∀ᶠ t in 𝓝 y, ∀ M ∈ W, pack (base h r t) (FrameTuple.matrix h r t * M) ∈ U := by
  let f := fun t : Vec (h+r*r) × Mat r => pack (base h r t.1) (FrameTuple.matrix h r t.1 * t.2)
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [f,pack,Fin.append_left,base]
      exact (continuous_apply _).comp continuous_fst
    · simp only [f,pack,Fin.append_right,Matrix.mul_apply,FrameTuple.matrix]
      fun_prop
  have he : f (y,1) = y := by simp only [f,mul_one,pack_base_matrix]
  obtain ⟨A,hA,W,hW,ht⟩ := mem_nhds_prod_iff.mp ((he ▸ hc.tendsto (y,1)) hU)
  refine ⟨W,hW,?_⟩
  filter_upwards [hA] with t ha M hm
  exact ht (show (t,M) ∈ A ×ˢ W from ⟨ha,hm⟩)


end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
