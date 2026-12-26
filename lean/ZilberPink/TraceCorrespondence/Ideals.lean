import ZilberPink.TraceCorrespondence.Isotropic
import ZilberPink.MovingPeriods.Lines
import ZilberPink.TernaryHeight.Generic
import ZilberPink.RationalCurves.Neat
import ZilberPink.PermutedSpinInduction

/-! Reduction from rank two to weight-zero isotropic ternary systems
for a family of continuous automorphisms of the completed loop group. -/

namespace ZilberPink.Coordinates

open Arithmetic Trace Fuchsian.SpinSquare
open private isotropic_of_splitForm from ZilberPink.TernaryHeight.Generic
noncomputable section

variable {A : ModelObj} {x z : A.X} {r : ℕ}

private theorem reference_trace {W : Variation A.M r} (E : W.ReferenceLattice z) :
    matrixTrace ((E.variation A.smooth).dyadicPi x) = matrixTrace (W.dyadicPi x) := by
  let U := E.variation A.smooth
  apply (dense_eta _).equalizer (U.continuous_matrixTrace x) (W.continuous_matrixTrace x)
  funext g
  obtain ⟨f⟩ := padic_complex_embedding 2
  apply f.injective
  change f (U.dyadicPi x (eta _ g)).trace = f (W.dyadicPi x (eta _ g)).trace
  simp only [AddMonoidHom.map_trace, Variation.map_dyadicPi_eta]
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  change ((E.variation A.smooth).transportChange γ).l.trace = (W.transportChange γ).l.trace
  rw [E.transportChange A.smooth γ, RationalChange.mul_l, RationalChange.mul_l,
    Matrix.trace_mul_comm, ← mul_assoc, ← RationalChange.mul_l, inv_mul_cancel]
  exact congrArg Matrix.trace (one_mul _)

/-- The ternary orbit hypothesis is only needed in weight zero with positive period
dimension. The change of reference lattice preserves the entire completed character. -/
theorem finite_traceOrbit_rank_le_two_of_isotropic {B : Type}
    {α : B → MulAut (A.M.LoopCompletion x)} (ha : ∀ b, Continuous (α b))
    (h : ∀ W : Variation A.M 3, W.weight = 0 → 0 < W.data.p (whole A.X) →
      Isotropic (W.Q x) → (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite)
    (V : Variation A.M r) (hr : r ≤ 2) :
    (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite := by
  by_cases hz : V.data.p (whole A.X) = 0
  · exact V.finite_dyadic_of_finite_monodromy A.smooth ha
      (V.finite_monodromy_of_period_zero A.smooth hz x)
  have hp : 0 < V.data.p (whole A.X) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hz)
  obtain ⟨i, j, he⟩ := V.adjacent_of_positive_period hp
  have hij : i ≠ j := by rintro rfl; omega
  have hr' : r = 2 := by omega
  subst r
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth x
  apply (D.finite_dyadic_moving_iff ha).mp
  let U := D.moving.weighted
  have hu : 0 < U.V.data.p (whole A.X) := by
    change 0 < D.moving.variation.data.p _
    rwa [D.moving_period]
  obtain ⟨W, hw, heq, z, E, hs⟩ := elliptic_split (S := A) D hp
  change U = _ at heq
  change (traceOrbit α (matrixTrace (U.V.dyadicPi x))).Finite
  rw [heq] at hu ⊢
  change (traceOrbit α (matrixTrace (W.dyadicPi x))).Finite
  rw [← reference_trace E]
  exact h (E.variation A.smooth) hw (by rwa [E.data_eq]) (isotropic_of_splitForm hs)

end
end ZilberPink.Coordinates

/-!
# Dyadic trace orbits from spanning ternary ideals

The loop matrices of a variation are recovered from the matrices on
spanning subsystems. Rational ternary ideals supply such subsystems of
the moving Lie algebra when its monodromy has unipotent generators.
-/

namespace ZilberPink.Coordinates.Variation.Subsystem

open Matrix Tannakian
noncomputable section

variable {X I : Type} [TopologicalSpace X] {k r : ℕ} {d : I → ℕ}
    {M : ProjectiveModel X k} {V : Variation M r} {E : ∀ i, IntegralEmbedding r (d i)}

/-- Spanning suffices. The images of the subsystems may overlap. -/
theorem spanning_character (A : ∀ i, V.Subsystem (E i)) (hs : (⨆ i, (E i).space) = ⊤) (x : X) :
    powerTrace 1 (V.piMatrices (M.point x)) ∈
      joint (fun i => (A i).variation.piMatrices (M.point x)) := by
  let ρ := V.piMatrices (M.point x)
  let σ i := (A i).variation.piMatrices (M.point x)
  let W := (joint σ).toSubmodule
  have he (i : I) (g : M.Loops x) : ρ g * (E i).A = (E i).A * σ i g := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    subst g
    exact ((A i).intertwine_transport γ).symm
  have hv (j : Fin r) (v : Vec r) : (fun g => (ρ g).mulVec v j) ∈ W := by
    refine Submodule.iSup_induction (motive := fun v => (fun g => (ρ g).mulVec v j) ∈ W)
      (fun i => (E i).space) (show v ∈ ⨆ i, (E i).space by rw [hs]; trivial) ?_ ?_ ?_
    · rintro i _ ⟨u, rfl⟩
      change (fun g => (ρ g).mulVec ((E i).A.mulVec u) j) ∈ W
      simp only [mulVec_mulVec, he]
      exact sandwich_mem W (σ i)
        (fun a b => coefficients_le_joint σ i (entry_mem (σ i) (true, a, b)))
        (E i).A (fun a (_ : Fin 1) => u a) j 0
    · simp only [mulVec_zero, Pi.zero_apply]
      exact W.zero_mem
    intro u w hu hw
    simp only [mulVec_add, Pi.add_apply]
    exact W.add_mem hu hw
  have ht : Arithmetic.matrixTrace ρ ∈ W := trace_mem W ρ fun j l => by
    simpa only [mulVec_single_one, col_apply] using hv j (Pi.single l 1)
  have hf : powerTrace 1 ρ = Arithmetic.matrixTrace ρ := funext fun g => by
    rw [powerTrace, pow_one]
    rfl
  change powerTrace 1 ρ ∈ W
  rwa [hf]

end
end ZilberPink.Coordinates.Variation.Subsystem

namespace ZilberPink.Fuchsian.SpinSquare

open Coordinates AffineLine Arithmetic FilteredLine Dimension ModelConjugation
noncomputable section

variable {P : Finset ℂ} (x : Space P) {r : ℕ}

theorem complex_orbit_rank_le_two (V : Variation (model P) r) (hr : r ≤ 2) :
    (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite :=
  finite_traceOrbit_rank_le_two_of_isotropic (A := ClosedFamily.plane P) (continuous_complexAction x)
    (fun _ _ _ h => complex_orbit_of_isotropic x h) V hr

theorem complex_orbit_of_unipotents {W : Variation (model P) 3} {z : Space P}
    (hu : W.UnipotentGenerators z) :
    (traceOrbit (complexAction x) (matrixTrace (W.dyadicPi x))).Finite := by
  by_cases h : 0 < W.data.p (whole (Space P))
  · exact complex_orbit_of_isotropic x (TernaryHeight.isotropic_of_generators (A := LineProduct.base P) h hu)
  have hz : W.data.p (whole (Space P)) = 0 := le_antisymm (le_of_not_gt h) (Int.natCast_nonneg _)
  exact W.finite_dyadic_of_finite_monodromy (smooth P) (continuous_complexAction x)
    (W.finite_monodromy_of_period_zero (smooth P) hz x)

theorem complex_orbit_of_neat {W : Variation (model P) 3} {z : Space P}
    (hn : NeatLevel (W.monodromyGroup z)) :
    (traceOrbit (complexAction x) (matrixTrace (W.dyadicPi x))).Finite :=
  complex_orbit_of_unipotents x (unipotentGenerators_of_neat W z hn)

variable {x} {V : Variation (model P) r}

theorem complex_orbit_of_ternary_ideals (D : V.MonodromySplit (smooth P) x)
    (hi : TernaryIdeals (A := LineProduct.base P) D) (hu : D.moving.variation.UnipotentGenerators x) :
    (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite := by
  obtain ⟨n, J, hJ, ht, _⟩ := FrickeIdeal.ideal_decomposition D
  choose E hE hA using fun i => ideal_subsystem (S := LineProduct.base P) D (J i) hi (hJ i)
    (D.preserves_ideal_of_unipotent_generators (J i) (hJ i) hu)
  let A i := Classical.choice (hA i)
  let U i := (A i).variation
  have h i := complex_orbit_of_unipotents x (hu.subsystem (A i))
  have hs : (⨆ i, (E i).space) = ⊤ := by simpa only [hE] using ht
  have hc := Variation.Subsystem.spanning_character A hs x
  have ha := continuous_complexAction x
  exact (D.finite_dyadic_moving_iff ha).mp
    (D.moving.variation.finite_dyadic_of_joint_power U (smooth P) ha Nat.zero_lt_one h hc)

theorem complex_orbit_of_small_ideals (hi : SmallIdeals (B := LineProduct.base P) V x)
    (hg : V.UnipotentGenerators x ∨ NeatLevel (V.monodromyGroup x)) :
    (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite := by
  have hu := hg.elim id (unipotentGenerators_of_neat V x)
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) x
  exact complex_orbit_of_ternary_ideals D (hi.ternary_of_unipotent hu D) (hu.moving D)

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)

theorem arithmetic_of_small_ideals (hi : SmallIdeals (B := LineProduct.base P) V x)
    (hg : V.UnipotentGenerators x ∨ NeatLevel (V.monodromyGroup x)) :
    ArithmeticConnection V ∧ (traceOrbit (galoisAction hp hx) (matrixTrace (V.dyadicPi x))).Finite := by
  have hu := hg.elim id (unipotentGenerators_of_neat V x)
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth (smooth P) x
  exact ⟨Permuted.arithmetic_ternary D (hi.ternary_of_unipotent hu D) hp,
    finite_of_complex x _ (complex_orbit_of_small_ideals hi hg) hp hx⟩

theorem both_of_small_ideals (D : V.MonodromySplit (smooth P) x)
    (hi : SmallIdeals (B := LineProduct.base P) V x)
    (hg : V.UnipotentGenerators x ∨ NeatLevel (V.monodromyGroup x)) :
    HasAdjoint hp hx D ∧ ∃ T, Presents D D.moving.variation.label T ∧ Defined P T := by
  obtain ⟨ha, hf⟩ := arithmetic_of_small_ideals hp hx hi hg
  exact ⟨hasAdjoint_of_finiteTrace hp hx D hf, ha.presentation hp D⟩

end
end ZilberPink.Fuchsian.SpinSquare
