import ZilberPink.GramFieldDeck
import ZilberPink.GramFieldScalar
import ZilberPink.GramFieldEllipsoid

namespace ZilberPink.GramField

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian RiemannCover GramLeak MeasureTheory
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
    {G : Type} [Group G] [Finite G] (D : ArithmeticFrame.Deck M G)

/-- Comparing each of the finitely many translates of the target
hole costs a fixed geometric constant. -/
theorem orbit_bound {x y : M.Ω} {V W : Set M.Ω} (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ X Y : Frame (Fin r),
        (∀ z ∈ V, H.value z = metric X) → (∀ z ∈ W, H.value z = metric Y) → ∀ g,
          ‖relative ((ρ g)⁻¹.permMatrix ℂ) X Y‖ ≤ Real.exp (L*Real.sqrt (H.total (flat D).base)) := by
  let C := flat D
  let U (g : G) := C.deck g⁻¹ ⁻¹' W
  have hU (g : G) : U g ∈ 𝓝 (C.deck g y) := by
    apply (C.continuous g⁻¹).continuousAt
    rw [flat_cancel]
    exact hW
  choose L hL hh using fun g => metric_variation C hV (hU g)
  letI := Fintype.ofFinite G
  refine ⟨∑ g, L g,Finset.sum_nonneg fun g _ => hL g,fun r ρ H hH X Y hx hy g => ?_⟩
  have hx' := hx _ (mem_of_mem_nhds hV)
  have hy' := hy _ (mem_of_mem_nhds hW)
  have he (z : M.Ω) (hz : z ∈ U g) : H.value z = H.value (C.deck g y) := by
    have he : C.deck g (C.deck g⁻¹ z) = z := by simpa using flat_cancel D g⁻¹ z
    rw [← he,H.equivariant,H.equivariant g y,hy _ hz,hy']
  have h := hh g r (rep ρ) H hH (fun z hz => (hx z hz).trans hx'.symm) he
  have hb := Finset.single_le_sum (s := Finset.univ) (fun t _ => hL t) (Finset.mem_univ g)
  refine bound_of_variation X Y fun v hv => ?_
  have ha := (abs_le.mp (h v hv)).1
  have hd : logNorm (H.value (C.deck g y)) v = logNorm (metric Y) (((ρ g)⁻¹.permMatrix ℂ).mulVec v) := by
    rw [H.equivariant,hy',logNorm,logNorm,qForm_change]
    rfl
  rw [hx',hd] at ha
  have hc := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (H.total C.base))
  unfold C at ha hc
  linarith only [ha,hc]

end
end ZilberPink.GramField
