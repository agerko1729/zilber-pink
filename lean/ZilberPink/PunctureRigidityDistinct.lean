import ZilberPink.PunctureMarksPresentation

/-!
# Replacing a pole list by distinct representatives
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace DistinctSites

/-- Keep the parameters while resizing the polynomial slots for the new list. -/
def resize (W : Slots d l → Ring h) (m : ℕ) : Slots d m → Ring h :=
  Sum.elim (fun i => (scalarPart W).coeff i.val)
    (Sum.elim (fun i => (matrixPart W i.1 i.2.1).coeff i.2.2.val) (fun _ => 0))

theorem resize_eq {s : Vec h} (hs : scalarPart (basis W s) = polePolynomial P) :
    basis (resize W P.card) s = presentation P d (matrixPart (basis W s)) 0 := by
  funext k
  rcases k with i|i|i
  · change Specialization.value s ((scalarPart W).coeff i.val) = (polePolynomial P).coeff i.val
    rw [← Polynomial.coeff_map,scalar_basis,hs]
  · change Specialization.value s ((matrixPart W i.1 i.2.1).coeff i.2.2.val) =
      (matrixPart (basis W s) i.1 i.2.1).coeff i.2.2.val
    have he : (matrixPart W i.1 i.2.1).map (Specialization.value s) = matrixPart (basis W s) i.1 i.2.1 :=
      congrFun (congrFun (matrix_basis W s) i.1) i.2.1
    rw [← Polynomial.coeff_map,he]
  exact map_zero (Specialization.value s)

theorem coeff_resize {s : Vec h} (hs : scalarPart (basis W s) = polePolynomial P)
    (hn : NormalSplit P (coeff W s) d) : coeff (resize W P.card) s = coeff W s := by
  obtain ⟨N,he,hN⟩ := exists_clears hn.fitted
  have hc : Clears P 1 (matrixPart (basis W s)) (coeff W s) := central_clears _ hs
  have hM : matrixPart (basis W s) = N := by
    apply Matrix.ext
    intro i j
    apply Polynomial.eq_of_infinite_eval_eq
    refine P.finite_toSet.infinite_compl.mono fun t ht => ?_
    exact congrArg (fun K : Mat r => K i j) ((hc t ht).trans (he t ht).symm)
  have hm : matrixPart (presentation P d N 0) = N := hN.assemble_coefficients
  funext t
  simp only [coeff,system,resize_eq hs,hM,hs,presentation_scalar,hm]

theorem selection {f : Fin l → ℂ} (hf : Finset.univ.image f = P) :
    ∃ π : Fin P.card → Fin l, f ∘ π = numbered P := by
  have he (i : Fin P.card) : ∃ j, f j = numbered P i := by
    have hi : numbered P i ∈ Finset.univ.image f := by rw [hf];exact (numbering P i).property
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    exact ⟨j,hj⟩
  choose π hπ using he
  exact ⟨π,funext hπ⟩

theorem exists_based {V : Variation (AffineLine.model P) r} {z : punctured P}
    (hp : punctures v (base h r y) = P) (hs : scalarPart (basis W (base h r y)) = polePolynomial P)
    (hn : NormalSplit P (coeff W (base h r y)) d)
    (hV : ∃ R : Realization V (coeff W (base h r y)), ConjugateReturn.initial z R = FrameTuple.matrix h r y) :
    ∃ π : Fin P.card → Fin l, BasedPresentation (resize W P.card) (fun u => v u ∘ π) V z y := by
  obtain ⟨π,hπ⟩ := selection hp
  have he := coeff_resize hs hn
  refine ⟨π,?_,?_,?_,?_,?_⟩
  · change Finset.univ.image (v (base h r y) ∘ π) = P
    rw [hπ,numbered_image]
  · change Injective (v (base h r y) ∘ π)
    rw [hπ]
    exact numbered_injective
  · rw [resize_eq hs,presentation_scalar]
  · rwa [he]
  rwa [he]

end DistinctSites

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
