import ZilberPink.OrbitComponentOpen
import ZilberPink.OrbitComponentPiece
import ZilberPink.MovingPrimeField

/-!
# Arithmetic equations for the regular open in a moving prime
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Set ComplexGerms MvPolynomial Separation DiskMoments.FieldCover SheetReturns
open scoped Topology
noncomputable section

variable {n : ℕ} {p : PolyField n} {s : Finset (Fin n)} {x : Vec n}

theorem descends_of_coeff {E : CoeffField} {f : JetRing n} (h : ∀ e, f.coeff e ∈ E) :
    ∃ g : Affine.Poly E n, MvPolynomial.map (algebraMap E ℂ) g = f := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro a ha
  obtain ⟨e,_,rfl⟩ := mem_coeffs_iff.mp ha
  exact ⟨⟨_,h e⟩,rfl⟩

theorem Chart.arithmetic_regularOpen (A : Chart s p x) (f : JetRing n) (E : CoeffField)
    (hP : Affine.Zeros E A.prime = PrimeChart.locus A.prime)
    (hp : ∀ i e, (p i).coeff e ∈ E) (hf : ∀ e, f.coeff e ∈ E) :
    ArithmeticPiece E (A.regularOpen f) := by
  choose q hq using fun i => descends_of_coeff (hp i)
  obtain ⟨g,hg⟩ := descends_of_coeff hf
  let M : Matrix (Fin n) (Fin n) (Affine.Poly E n) := fun i j => pderiv j (q i)
  have hj : MvPolynomial.map (algebraMap E ℂ) M.det = (jac p).det := by
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    funext i j
    change MvPolynomial.map (algebraMap E ℂ) (pderiv j (q i)) = pderiv j (p i)
    rw [← pderiv_map,hq]
  refine ⟨Affine.ideal E A.prime,{M.det*g},Set.ext fun v => ?_⟩
  simp only [regularOpen,mem_setOf_eq,mem_singleton_iff,exists_eq_left,← hP]
  change (_ ∧ _) ↔ (_ ∧ eval₂ (algebraMap E ℂ) v (M.det*g) ≠ 0)
  have ht : MvPolynomial.map (algebraMap E ℂ) (M.det*g) = (jac p).det*f := by rw [map_mul,hj,hg]
  rw [eval₂_eq_eval_map,ht]
  rfl

namespace MaximalSystem
variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → Vec n}

theorem exists_regular_field (N : MaximalSystem L u y) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∃ d : ℕ → ℕ, Subpower L d u ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ (E : CoeffField) (_ : NumberField E), Gaussian.field ≤ E ∧ Module.finrank ℚ E ≤ d a ∧
      ∀ F : CoeffField, E ≤ F → ∀ f : JetRing n, (∀ e, f.coeff e ∈ F) →
        let S := (N.chart a).regularOpen f
        ArithmeticPiece F S ∧ IsPreconnected S ∧ ∀ v ∈ S, RegularAt S v (dimension N.s) := by
  obtain ⟨d,hd,h⟩ := N.exists_defining_field hu
  refine ⟨d,hd,?_⟩
  filter_upwards [h,N.system.zero] with a h hx
  obtain ⟨E,hE,he,hd,hp,h⟩ := h
  exact ⟨E,hE,he,hd,fun F hF f hf =>
    ⟨(N.chart a).arithmetic_regularOpen f F (h _ hF).2 (fun i e => hF (hp i e)) hf,
     (N.chart a).preconnected_regularOpen f,fun _ hv => (N.chart a).regularAt_open f hx hv⟩⟩

end MaximalSystem
end
end ZilberPink.Precision.Locus
