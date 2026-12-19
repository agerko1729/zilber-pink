import ZilberPink.OrbitComponentContainment
import ZilberPink.OrbitComponentField

/-!
# Restricting a moving prime over a fixed arithmetic piece
-/

namespace ZilberPink.SheetReturns.ArithmeticPiece

open Set Filter Coordinates MvPolynomial Separation Precision Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n r : ℕ} {E : CoeffField} {S : Set (Vec n)}

private theorem finite_family (I : Set (Affine.Poly E n)) :
    ∃ F : Finset (Affine.Poly E n), ∀ v : Vec n,
      (∀ p ∈ I, eval₂ (algebraMap E ℂ) v p = 0) ↔ ∀ p ∈ F, eval₂ (algebraMap E ℂ) v p = 0 := by
  obtain ⟨F,_,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset I).mp
    (show (Ideal.span I).FG from IsNoetherian.noetherian _)
  refine ⟨F,fun v => ?_⟩
  let K := RingHom.ker (eval₂Hom (algebraMap E ℂ) v)
  change (I ⊆ K) ↔ (↑F : Set (Affine.Poly E n)) ⊆ K
  rw [← Submodule.span_le,he,Submodule.span_le]

theorem finite_equations (h : ArithmeticPiece E S) :
    ∃ I U : Finset (Affine.Poly E n), ∀ v, v ∈ S ↔
      (∀ p ∈ I, eval₂ (algebraMap E ℂ) v p = 0) ∧ ∃ p ∈ U, eval₂ (algebraMap E ℂ) v p ≠ 0 := by
  obtain ⟨I,U,rfl⟩ := h
  obtain ⟨J,hJ⟩ := finite_family I
  obtain ⟨V,hV⟩ := finite_family U
  refine ⟨J,V,fun v => ?_⟩
  have he := not_congr (hV v)
  push Not at he
  exact and_congr (hJ v) he

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec r} [NumberField E]

theorem projection (h : ArithmeticPiece E S) (N : Locus.MaximalSystem L u x)
    (hu : Tendsto u (L : Filter ℕ) atTop) (ι : Fin n → Fin r) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∘ ι ∈ S) :
    ∃ f : JetRing r, (∀ e, f.coeff e ∈ E) ∧ LowHeight L u (fun _ => f) ∧
      ∀ᶠ a in (L : Filter ℕ), eval (x a) f ≠ 0 ∧
        MapsTo (fun v => v ∘ ι) ((N.chart a).regularOpen f) S := by
  obtain ⟨I,U,h⟩ := (h.preimage ι).finite_equations
  let F : Affine.Poly E r → JetRing r := MvPolynomial.map (algebraMap E ℂ)
  have he (p) (v) : eval v (F p) = eval₂ (algebraMap E ℂ) v p := eval_map ..
  have hl (p) : LowHeight L u (fun _ => F p) := lowHeight_const hu fun i => by
    unfold F
    rw [coeff_map]
    exact IsAlgebraic.algHom E.val (Algebra.IsAlgebraic.isAlgebraic _)
  have hi : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ I, F p ∈ (N.prime a).asIdeal := by
    apply (eventually_all_finset I).mpr
    intro p hp
    exact (N.low_iff hu (hl p)).mpr (hx.mono fun a ha => (he p _).trans (((h _).mp ha).1 p hp))
  have ho : ∀ᶠ a in (L : Filter ℕ), ∃ p : U, eval (x a) (F p.val) ≠ 0 := by
    filter_upwards [hx] with a ha
    obtain ⟨p,hp,hn⟩ := ((h _).mp ha).2
    exact ⟨⟨p,hp⟩,by rwa [he]⟩
  obtain ⟨p,hp⟩ := Ultrafilter.eventually_exists_iff.mp ho
  refine ⟨F p.val,fun e => ?_,hl _,?_⟩
  · unfold F
    rw [coeff_map]
    exact (p.val.coeff e).property
  filter_upwards [hi,hp] with a hi hp
  refine ⟨hp,fun v hv => (h _).mpr ⟨fun p hp => (he _ _).symm.trans (hv.1 _ (hi _ hp)),p.val,p.property,?_⟩⟩
  have hn := hv.2
  rw [map_mul,mul_ne_zero_iff,he] at hn
  exact hn.2

end
end ZilberPink.SheetReturns.ArithmeticPiece
