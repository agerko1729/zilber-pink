import ZilberPink.SpinSquareTransport
import ZilberPink.TensorMotionConclusion

/-!
# Integral conjugate traces for ternary systems in a split integral marking

The determinant twist disappears after squaring a loop. Its trace
is then a polynomial in the return entries of the rank-two variation.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter
open scoped Topology Matrix.Norms.Frobenius
variable {P : Finset ℂ} {V : Variation (model P) 3}

open PathCover Tannakian ScottMotion Infinitesimal.Equations.Filtered
variable {z : Space P}

theorem Roots.character (L : Roots V) (x : Space P) :
    powerTrace 2 (V.piMatrices ((model P).point x)) ∈
      coefficients (L.atlas.variation.piMatrices ((model P).point x)) := by
  let ρ := L.atlas.variation.piMatrices ((model P).point x)
  let f := fun i j g => ρ (g^2) i j
  let Q := coefficients ρ
  have hm (i j : Fin 2) : f i j ∈ Q := entry_pow_mem ρ (true,i,j) 2
  have he : powerTrace 2 (V.piMatrices ((model P).point x)) =
      f 0 0 ^ 2 + (f 0 0 * f 1 1 + f 0 1 * f 1 0) + f 1 1 ^ 2 := by
    funext g
    rw [powerTrace,L.trace_square x g]
    simp [sym,Matrix.trace,Fin.sum_univ_three,f,ρ]
  rw [he]
  exact Q.add_mem (Q.add_mem (Q.pow_mem (hm 0 0) 2)
    (Q.add_mem (Q.mul_mem (hm 0 0) (hm 1 1)) (Q.mul_mem (hm 0 1) (hm 1 0)))) (Q.pow_mem (hm 1 1) 2)

theorem Roots.omits (L : Roots V) (w : punctured P) : OmitsDisks V w := by
  let x := of w.val w.property
  let U := L.atlas.variation
  apply MovingSystem.of_joint_power (x:=x) (fun _ : Unit => U) V
    (fun _ => EllipticMotion.of_rank_le_two U (by decide) _) (m:=2) (by decide)
  exact coefficients_le_joint _ () (L.character x)

theorem omits_of_lattice (D : V.ReferenceLattice z) (h : SplitForm (D.e.pushPairing D.Q))
    (w : punctured P) : OmitsDisks V w := by
  apply Legendre.EllipticMotion.of_remarking D
  obtain ⟨L⟩ := exists_roots (V:=D.variation (smooth P)) h (fun _ => rfl)
  exact L.omits w

theorem omits_of_splitForm (h : SplitForm (V.Q z)) (w : punctured P) : OmitsDisks V w := by
  apply omits_of_lattice (V.originalLattice z) _ w
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c,hc,fun v => ?_⟩
  change pairing ((1 : RationalChange 3).pushPairing (V.Q z)) v v = _
  rw [RationalChange.pairing_pushPairing,show (1 : RationalChange 3).v = 1 from rfl,one_mulVec,he]

theorem integral_spectra (D : V.ReferenceLattice z) (h : SplitForm (D.e.pushPairing D.Q))
    {A : ℂ → Mat 3} (C : Realization V A) (hA : LogarithmicEnds P A) : IntegralSpectra P A :=
  (omitsDisks_iff_spectra C hA (EllipticMotion.analytic_conjugates (C.regular_of_logarithmicEnds hA))).mp
    (omits_of_lattice D h (defaultMark P))

theorem realization (D : V.ReferenceLattice z) (h : SplitForm (D.e.pushPairing D.Q)) :
    Nonempty (V.MovingLoopRealization (smooth P)) :=
  EllipticMotion.realization_of_omission (omits_of_lattice D h (defaultMark P))

end
end ZilberPink.Fuchsian.SpinSquare
