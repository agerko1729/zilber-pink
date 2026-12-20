import ZilberPink.ScottMotionData
import ZilberPink.BoundaryFamilyConstant
import ZilberPink.MNTransport
import ZilberPink.AADTrace

/-!
# Conjugate returns under a change of normalized equation
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {x : punctured P}
    {A B : ℂ → Mat r} {V W : Variation (model P) r} {d f : Fin r → ℤ}
    (C : Realization V A) (D : Realization W B) (hA : NormalSplit P A d) (hB : NormalSplit P B f)

variable (σ : ArithmeticAut) {y : punctured (P.image σ)} (e : Change ⟨P,x⟩ ⟨P.image σ,y⟩)
    (hy : σ x.val = y.val)

include hy in
/-- An arbitrary intertwiner at the original mark induces an intertwiner
at the corresponding conjugated mark. Only the horizontal comparison
is conjugated. No operation on analytic continuation paths by the field
automorphism is used. -/
theorem moved_intertwines (T : Mat r)
    (ht : ∀ g, W.loopMatrices (classicalLine P) x g * T = T * V.loopMatrices (classicalLine P) x g)
    (g : FundamentalGroup (punctured P) x) :
    moved D hB σ e g * σ.toRingHom.mapMatrix T = σ.toRingHom.mapMatrix T * moved C hA σ e g := by
  have ha : AnalyticOnNhd ℂ A (punctured P) := fun _ hz => C.analytic_connection hz
  have hb : AnalyticOnNhd ℂ B (punctured P) := fun _ hz => D.analytic_connection hz
  have hh (γ : Path x x) : returnMatrix B γ (initial x D) * T = T * returnMatrix A γ (initial x C) := by
    rw [initial,initial,D.returnMatrix_eq_betti γ,C.returnMatrix_eq_betti γ]
    exact ht _
  obtain ⟨F,hF,h₀⟩ := (BoundaryFamily.generates_all.intertwines_iff_horizontal ha hb
    (initial_det x C) (initial_det x D) T).mp (fun γ _ => hh γ)
  have hr := hF.regular_of_logarithmicEnds hA.fitted.logarithmicEnds hB.fitted.logarithmicEnds
  have hf := hF.conjugate_moving hr σ Subset.rfl
  have he : conjugate σ F y.val = σ.toRingHom.mapMatrix (initial x D) * σ.toRingHom.mapMatrix T *
      (σ.toRingHom.mapMatrix (initial x C))⁻¹ := by
    rw [← hy,conjugate_apply,h₀,map_mul,map_mul]
    rw [show σ.toRingHom.mapMatrix (initial x C)⁻¹ = (σ.toRingHom.mapMatrix (initial x C))⁻¹ from
      EndHodge.map_inv σ.toRingHom (initial_det x C)]
  have hc := (BoundaryFamily.generates_all.intertwines_iff_horizontal (analytic_image hA σ)
    (analytic_image hB σ) (initial_map_det x C σ) (initial_map_det x D σ) (σ.toRingHom.mapMatrix T)).mpr
      ⟨_,hf,he⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (e.loops g).toPath
  change FundamentalGroup.fromPath (.mk γ) = e.loops g at hγ
  change returnRep (analytic_image hB σ) y (initial_map_det x D σ) (e.loops g) * _ =
    _ * returnRep (analytic_image hA σ) y (initial_map_det x C σ) (e.loops g)
  rw [←hγ,returnRep_loop,returnRep_loop]
  exact hc γ (mem_univ γ)

include hy in
theorem moved_eq (E : Realization V B) : moved C hA σ e = moved E hB σ e := by
  apply MonoidHom.ext
  intro g
  simpa only [map_one,mul_one,one_mul] using
    (moved_intertwines C E hA hB σ e hy 1 (fun _ => by simp) g).symm

include hy in
theorem moved_trace_eq (h : V.EqualLoopTraces W) (g : FundamentalGroup (punctured P) x) :
    (moved C hA σ e g).trace = (moved D hB σ e g).trace := by
  let z := of x.val x.property
  obtain ⟨T,ht⟩ := V.exists_rationalChange_of_loop_trace W z (smooth P) (h z)
  have hT (g : FundamentalGroup (punctured P) x) :
      W.loopMatrices (classicalLine P) x g * T.l = T.l * V.loopMatrices (classicalLine P) x g := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    rw [←hγ,V.loopMatrices_path,W.loopMatrices_path]
    exact (ht _).symm
  have hd := (isUnit_iff_isUnit_det T.l).mpr (isUnit_iff_ne_zero.mpr T.det_left_ne_zero)
  exact (Scott.trace_eq_of_similar (hd.map σ.toRingHom.mapMatrix)
    (moved_intertwines C D hA hB σ e hy T.l hT g)).symm

end
end ZilberPink.ScottMotion
