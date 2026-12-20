import ZilberPink.FrickeBlockDescription
import ZilberPink.FrickeBlockSpectrum
import ZilberPink.FrickeBlockWords
import ZilberPink.FrickeSpinArithmetic

/-!
# Arithmetic connections from complex blocks of ordinary monodromy
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates AffineLine PathCover ConjugateReturn FrickeBlock
open Infinitesimal RiemannCover.Inertia PlaneVariation Set
open scoped Matrix.Norms.Frobenius
noncomputable section

local notation "P" => Fricke.points

theorem ArithmeticConnection.three_point_algebraic_blocks {r : ℕ} (V : Variation (model P) r)
    (x : punctured P) (hx : IsAlgebraic ℚ x.val) (D : Description (V.algebraicMonodromy (of x.val x.property))) :
    ArithmeticConnection V := by
  obtain ⟨A,C,_,ha,_⟩ := V.exists_regular_realization
  obtain ⟨a,b,h₁,h₂,h₃,hgen⟩ := Fricke.generators x
  obtain ⟨S,_,hs⟩ := exists_generating_loops P x
  apply (iff_algebraic_short algebraic_zero_one C ha hs hx).mpr
  intro γ _ σ
  let ρ := conjugateRep x C σ algebraic_zero_one ha
  have hρ (g) : ρ g ∈ V.algebraicMonodromy (of x.val x.property) :=
    conjugateRep_mem x C σ algebraic_zero_one ha hx g
  let g := FundamentalGroup.fromPath (.mk γ)
  have hj (i : Fin D.n) : IsAlgebraic ℚ ((D.E i).l (ρ g)).trace := by
    let τ := D.representation ρ hρ i
    have hm (q : Pole P) {u : FundamentalGroup (punctured P) x} (hu : Meridian (Physical.place q) u) :
        IsAlgebraic ℚ (τ u).trace ∧ IsAlgebraic ℚ (τ u).det :=
      algebraic_block (D.E i) (D.preserves i _ (hρ u))
        (fun _ ht => algebraic_spectrum x C σ algebraic_zero_one ha hx hu ht)
    exact algebraic_words τ hgen (D.small i)
      (hm (some ⟨1,by simp [Fricke.points]⟩) h₁)
      (hm (some ⟨0,by simp [Fricke.points]⟩) h₂) (hm none h₃).1
      (fun hi => ⟨D.orthogonal i hi _ (hρ a),D.orthogonal i hi _ (hρ b)⟩) g
  have hh : IsAlgebraic ℚ (ρ g).trace := by
    rw [D.trace_eq]
    exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).sum_mem fun i _ => mem_algebraicClosure_iff.mpr (hj i))
  unfold ρ g at hh
  rw [conjugateRep,returnRep_trace,returnRep_loop] at hh
  exact hh

theorem ArithmeticConnection.three_point_blocks {r : ℕ} (V : Variation (model P) r)
    (x : punctured P) (hx : IsAlgebraic ℚ x.val)
    (D : Description (RationalChange.l '' (V.monodromyGroup (of x.val x.property) : Set (RationalChange r)))) :
    ArithmeticConnection V :=
  three_point_algebraic_blocks V x hx (D.extend (by rintro _ ⟨e,_,rfl⟩; exact e.det_left_ne_zero))

end
end ZilberPink.Fuchsian
