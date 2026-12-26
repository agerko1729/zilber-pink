import ZilberPink.ArithmeticTransport.Specialization
import ZilberPink.FamilyComparison.Residual
import ZilberPink.PermutedSpinTest
import ZilberPink.PunctureAlignPersistent
import ZilberPink.TransvectionTrace

/-!
# Reducing the full trace test

It suffices to test the three-point line and certain primitive moving
systems on lines exceptional in every arithmetic envelope.
-/

namespace ZilberPink.Coordinates.TubeModel.Envelope
open AffineLine RiemannCover Set Energy.Characters Family
noncomputable section
variable {P : Finset ℂ} {w : ℂ} (D : Envelope P w) {r : ℕ}

theorem exists_algebraic_fiber :
    ∃ y : D.T.M.Points, ∀ z ∈ (D.F.X y).P, IsAlgebraic ℚ z := by
  obtain ⟨y, _, hy, _, ha⟩ := D.ht.exists_algebraicPoint_in_chart D.T.M.definedOverAlgebraics_univ
    (mem_univ (D.T.M.value D.b)) (D.hj _) Filter.univ_mem
  refine ⟨D.T.M.point y, fun z hz => ?_⟩
  rw [←D.hp y] at hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  exact D.ht.chart_algebraic ha hy (D.s i)

variable {V : Variation (model (D.F.X D.b).P) r} (E : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (D.F.X D.b).w))

/-- Every parameter receives a variation with the moving character by continuation. -/
theorem joined_of_persistent (m : VerticalLift.Persistent (E := E)) (y : D.T.M.Points) :
    ∃ U : Variation (model (D.F.X y).P) E.s,
      Joined (⟨y, D.F.hodgeTrace y U⟩ : (D.F.sheets ℤ).Total)
        ⟨D.b, D.F.hodgeTrace D.b E.moving.variation⟩ := by
  letI := D.T.M.pathConnected_points
  obtain ⟨χ, α, _⟩ := D.F.exists_across (D.F.hodgeSheet D.b E.moving.variation).label
    (PathConnectedSpace.somePath D.b y)
  obtain ⟨U, _, _, _, he⟩ := m.arrival χ α
  have hu : D.F.hodgeTrace y U = readTrace ∘ χ :=
    funext fun g => congrArg readTrace (he g)
  refine ⟨U, ?_⟩
  rw [hu]
  exact ⟨α.symm.map (D.F.continuous_mapRaw readTrace)⟩

/-- One variation realizing the transported moving character suffices. -/
theorem full_of_joined (hw : IsAlgebraic ℚ w) {y : D.T.M.Points} {l : ℕ}
    (U : Variation (model (D.F.X y).P) l)
    (hj : Joined (⟨y, D.F.hodgeTrace y U⟩ : (D.F.sheets ℤ).Total) ⟨D.b, D.F.hodgeTrace D.b E.moving.variation⟩)
    (hf : D.F.FiniteHodgeOrbit D.b V) (hu : FullOrbit U (RiemannCover.mark (D.F.X y).w))
    (a : Space (D.F.X D.b).P) : FullOrbit V a := by
  apply finite_complex_change V (ClosedFamily.mark (D.F.X D.b).w) a
  apply (E.finite_dyadic_moving_iff (continuous_complexAction (ClosedFamily.mark (D.F.X D.b).w))).mp
  exact (D.chartFamily hw).specialize D.hj (V := U) (W := E.moving.variation) hj ((D.F.moving_orbit_iff V E).mpr hf) hu

theorem full_of_persistent (hw : IsAlgebraic ℚ w)
    {z : Space Fricke.points} {hz : IsAlgebraic ℚ (planePoint z).val} (h : ThreePointReturns hz)
    (m : VerticalLift.Persistent (E := E)) (a : Space (D.F.X D.b).P) : FullOrbit V a := by
  obtain ⟨y, hy⟩ := D.exists_algebraic_fiber
  obtain ⟨U, hj⟩ := D.joined_of_persistent E m y
  exact D.full_of_joined E hw U hj ((D.F.finite_iff_verticalLift _ _ E).mpr m.lift) (h.full hy U _) a

end
end ZilberPink.Coordinates.TubeModel.Envelope

/-!
## Consequences of the three-point test for persistent systems on complex lines
-/

namespace ZilberPink.Coordinates.AffineLine
open Set RiemannCover TubeModel Fuchsian Infinitesimal Equations.Filtered ScottMotion
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {z : Space Fricke.points} {hz : IsAlgebraic ℚ (planePoint z).val}
variable (h : ThreePointReturns hz)
include h

theorem full_off_exceptional (hn : ¬ AlwaysExceptional P)
    (V : Variation (model P) r) (x : Space P) : FullOrbit V x := by
  unfold AlwaysExceptional at hn
  push Not at hn
  obtain ⟨w, hw, D, hy⟩ := hn
  have H (U : Variation (model (D.F.X D.b).P) r) (a : Space (D.F.X D.b).P) : FullOrbit U a := by
    obtain ⟨E⟩ := U.exists_monodromySplit_smooth (smooth _) (ClosedFamily.mark (D.F.X D.b).w)
    exact D.full_of_persistent E hw h
      (Energy.Characters.Family.VerticalLift.persistent_off_exceptional (E := E) (ht := D.ht) D.hj D.hp
        D.stationary (D.arithmeticMark hw) hy) a
  rw [D.center] at H
  exact H V x

theorem full_of_omissions {V : Variation (model P) r} {w : PathCover.punctured P}
    (ho : OmitsDisks V w) (x : Space P) : FullOrbit V x := by
  let y := defaultMark P
  have hy := defaultMark_algebraic P
  obtain ⟨D⟩ := exists_envelope P hy y.property
  have H (U : Variation (model (D.F.X D.b).P) r) (t : PathCover.punctured (D.F.X D.b).P)
      (ht : OmitsDisks U t) (a : Space (D.F.X D.b).P) : FullOrbit U a := by
    let b := (D.F.X D.b).w
    obtain ⟨E⟩ := U.exists_monodromySplit_smooth (smooth _) (ClosedFamily.mark b)
    have hm := (EllipticMotion.omits_iff_moving E).mp (omitsDisks_change ht b)
    exact D.full_of_persistent E hy h
      (D.persistent_of_motion hy E (hm.aligns (D.arithmeticMark hy _))) a
  rw [D.center] at H
  exact H V w ho x

end
end ZilberPink.Coordinates.AffineLine

/-!
## Reduction of the full complex action to algebraic and residual primitive characters
-/

namespace ZilberPink.Coordinates
open Set AffineLine ClosedFamily RiemannCover TubeModel Fuchsian ScottMotion Arithmetic
noncomputable section

namespace AffineLine
variable {P : Finset ℂ} {r s : ℕ} {V : Variation (model P) r} {W : Variation (model P) s} {x : Space P}

theorem full_iff_of_equal (h : V.EqualLoopTraces W) : FullOrbit V x ↔ FullOrbit W x := by
  have hc := character_eq V h (planePoint x)
  have he : matrixTrace (V.dyadicPi x) = matrixTrace (W.dyadicPi x) := by
    funext a
    obtain ⟨b, rfl⟩ := (planeEquiv x).symm.surjective a
    exact congrFun hc b
  rw [FullOrbit, FullOrbit, he]

private theorem full_partition (D : V.LiePartition (A := plane P) x)
    (hv : FullOrbit D.first.variation x) (hw : FullOrbit D.second.variation x) : FullOrbit V x := by
  obtain ⟨E⟩ := V.exists_monodromySplit_smooth (smooth P) x
  have hu := E.loopInclusion_sum (A := plane P) D.first D.second D.full
  have he := hu.equalLoopTraces_of_rank (D.ranks.trans E.rank_eq.symm)
  apply (E.finite_dyadic_moving_iff (continuous_complexAction x)).mp
  exact (full_iff_of_equal he).mp (D.first.variation.finite_dyadic_of_directSum D.second.variation rfl x hv hw)

open SpinSquare.Permuted Infinitesimal.Equations.Filtered

/-- The test rank is bounded by the dimension of the original monodromy Lie algebra. -/
theorem full_of_primitive {y : Space Fricke.points} {hy : IsAlgebraic ℚ (planePoint y).val}
    (ht : ThreePointReturns hy) (w : PathCover.punctured P) (N : ℕ)
    (h : ∀ n ≤ N, n = 6 ∨ 8 ≤ n → ∀ W ∈ PrimitiveMotion.systems P w n,
      Residual W w → FullOrbit W (ClosedFamily.mark w))
    (V : Variation (model P) r) (hv : V.monodromyDimension (ClosedFamily.mark w) ≤ N) :
    FullOrbit V (ClosedFamily.mark w) := by
  let z := ClosedFamily.mark w
  apply of_residual_systems w N (fun U => FullOrbit U z) ?_ ?_ ?_ ?_ h V hv
  · exact fun U hs => SpinSquare.complex_orbit_dimension_le_five z U hs
  · exact fun _ ho => full_of_omissions ht ho z
  · exact fun _ E => (E.finite_dyadic_moving_iff (continuous_complexAction z)).mp
  · exact fun _ D => full_partition D

/-- For a fixed complex configuration only finitely many residual systems per
moving rank need to be tested. The lists are independent of the rank ceiling. -/
theorem finite_full_tests (w : PathCover.punctured P) :
    ∃ L : ∀ n, Finset (Variation (model P) n),
      (∀ n U, U ∈ L n → (n = 6 ∨ 8 ≤ n) ∧ U ∈ PrimitiveMotion.systems P w n ∧ Residual U w) ∧
      ∀ {y : Space Fricke.points} {hy : IsAlgebraic ℚ (planePoint y).val}, ThreePointReturns hy →
        ∀ N, ((∀ n ≤ N, ∀ U ∈ L n, FullOrbit U (ClosedFamily.mark w)) ↔
          ∀ r (V : Variation (model P) r), V.monodromyDimension (ClosedFamily.mark w) ≤ N →
            ∀ x : Space P, FullOrbit V x) := by
  classical
  let e := Homeomorph.refl (model P).Points
  let x := (model P).point (ClosedFamily.mark w)
  obtain ⟨S, hs, hg⟩ := (model P).finite_alphabet (smooth P) x
  choose L hL hrep using fun n => TraceBound.finite_representatives (smooth P) e x n hs hg
    {U | (n = 6 ∨ 8 ≤ n) ∧ U ∈ PrimitiveMotion.systems P w n ∧ Residual U w}
  refine ⟨L, fun n U h => hL n h, ?_⟩
  intro y hy ht N
  constructor
  · intro h r V hv z
    apply finite_complex_change V (ClosedFamily.mark w) z
    refine full_of_primitive ht w N ?_ V hv
    intro n hn hr U hu hj
    obtain ⟨W, hW, he⟩ := hrep n U ⟨hr, hu, hj⟩
    exact (full_iff_of_equal (U.equalLoopTraces_of_pointed W e x he)).mpr (h n hn W hW)
  exact fun h n hn U hu => h n U ((hL n hu).2.1.2.2.1.le.trans hn) _

end AffineLine

def AllFullOrbits : Prop :=
  ∀ (P : Finset ℂ) (r : ℕ) (V : Variation (model P) r) (x : Space P), FullOrbit V x

def ResidualFull : Prop :=
  ∀ P : Finset ℂ, AlwaysExceptional P → ∀ r, r = 6 ∨ 8 ≤ r →
    ∀ V ∈ PrimitiveMotion.systems P (defaultMark P) r,
      SpinSquare.Permuted.Residual V (defaultMark P) → FullOrbit V (ClosedFamily.mark (defaultMark P))

theorem allFullOrbits_iff {y : Space Fricke.points} (hy : IsAlgebraic ℚ (planePoint y).val) :
    AllFullOrbits ↔ ThreePointReturns hy ∧ ResidualFull := by
  constructor
  · intro h
    exact ⟨fun W => (fullOrbit_iff_returns algebraic_zero_one hy W.V).mp (h _ _ W.V y),
      fun P _ r _ V _ _ => h P r V _⟩
  rintro ⟨h₃, h⟩ P r V x
  by_cases he : AlwaysExceptional P
  · let w := defaultMark P
    exact finite_complex_change V (ClosedFamily.mark w) x
      (full_of_primitive h₃ w _ (fun n _ => h P he n) V le_rfl)
  exact full_off_exceptional h₃ he V x

end
end ZilberPink.Coordinates
