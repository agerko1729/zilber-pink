import ZilberPink.FamilyComparison.Comparison
import ZilberPink.FamilyComparison.Index
import ZilberPink.TernaryRigidity.Orbits
import ZilberPink.TubeEnvelope

/-!
# Arithmetic envelopes of punctured lines

An injective ordered presentation needs only the punctures as parameters.
The uniform index bound also applies to envelopes with extra coordinates.
-/

namespace ZilberPink.Coordinates.TubeModel.Envelope
open Set Function Energy.Characters RiemannCover AffineLine Arithmetic
noncomputable section
variable {P : Finset ℂ} {w : ℂ} (D : Envelope P w) (hw : IsAlgebraic ℚ w)

def chartFamily : D.F.ChartFamily D.j where
  sites := D.s
  poles x := D.hp (D.T.M.value x)
  sectionValue _ := w
  polynomial := AffineTest.Expression.const w
  stable φ _ := (φ.fix hw).symm
  marks b := (D.mark b).symm

include hw

theorem realizesTransport : D.F.RealizesTransport D.b :=
  (D.chartFamily hw).realizesTransport (D.hj _) D.generic

variable {r : ℕ} (V : Variation (model (D.F.X D.b).P) r)
local notation "z" => RiemannCover.mark (Plane.w (D.F.X D.b))

theorem lift_of_orbit (E : V.MonodromySplit (smooth _) z)
    (h : (traceOrbit (complexAction z) (matrixTrace (V.dyadicPi z))).Finite) :
    Nonempty (D.F.VerticalLift D.b V E) :=
  (D.F.finite_iff_verticalLift D.b V E).mp
    (Family.RealizesTransport.orbit_bound D.F D.b V (D.realizesTransport hw) h).1

theorem lift_small (E : V.MonodromySplit (smooth _) z)
    (h : r ≤ 3 ∨ V.monodromyDimension z ≤ 5) : Nonempty (D.F.VerticalLift D.b V E) :=
  D.lift_of_orbit hw V E (h.elim (Fuchsian.SpinSquare.complex_orbit_le_three z V)
    (Fuchsian.SpinSquare.complex_orbit_dimension_le_five z V))

end
end ZilberPink.Coordinates.TubeModel.Envelope

/-!
## The field of the ordered punctures

In an injective ordered presentation there is no need to fix any
additional chart coordinates. Every finite set of punctures admits
such an envelope at any algebraic ordinary mark
-/

namespace ZilberPink.Coordinates.TubeModel
open Set Function Energy.Characters RiemannCover AffineLine Arithmetic
open scoped Topology
noncomputable section

namespace Envelope
variable {P : Finset ℂ} {w : ℂ} (D : Envelope P w) (hw : IsAlgebraic ℚ w)
    (hi : Injective (fun t => D.T.M.chart D.j t ∘ D.s))
local notation "v" => D.T.M.chart D.j (D.T.M.value D.b)
local notation "z" => Plane.w (D.F.X D.b)
local notation "Z" => Finset.univ.image (D.T.M.chart D.j (D.T.M.value D.b))
include hi hw

theorem ordered_action_closure : closure (D.F.geometricActions D.b) = coefficientActions z P := by
  let L := D.chartFamily hw
  have hZ : P ⊆ Z := by
    have h := L.poles_subset (b := D.b)
    rwa [D.center] at h
  rw [L.action_closure (D.hj _) D.ht D.generic]
  apply Subset.antisymm
  · rintro _ ⟨σ, hσ, he⟩
    exact ⟨σ,⟨fun c hc => hσ.1 c (hZ hc), hσ.2⟩, he⟩
  rintro _ ⟨σ, hσ, he⟩
  let φ : ArithmeticAut := AlgEquiv.ofRingEquiv (f := σ.val) hσ.2
  have hs (i : Fin P.card) : v (D.s i) ∈ P := by
    have h : v (D.s i) ∈ (D.F.X D.b).P := by
      rw [←L.poles]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rwa [D.center] at h
  have h := (D.ht.chart_act φ (D.hj (D.T.M.value D.b))).2
  have hc : D.ht.act φ (D.T.M.value D.b) = D.T.M.value D.b := by
    apply hi
    change D.T.M.chart D.j _ ∘ D.s = _
    rw [h]
    exact funext fun i => hσ.1 _ (hs i)
  rw [hc] at h
  refine ⟨σ,⟨?_, hσ.2⟩, he⟩
  intro t ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
  exact (congrFun h i).symm

theorem ordered_lift_iff {r : ℕ} (V : Variation (model (D.F.X D.b).P) r)
    (E : V.MonodromySplit (smooth _) (RiemannCover.mark z)) :
    Nonempty (D.F.VerticalLift D.b V E) ↔ ((fun f => character V z ∘ f) '' coefficientActions z P).Finite :=
  (D.F.finite_iff_verticalLift D.b V E).symm.trans
    (D.F.finite_iff_coefficient_orbit D.b V (D.ordered_action_closure hw hi)).1

end Envelope

theorem exists_action_envelope (P : Finset ℂ) {w : ℂ} (hw : IsAlgebraic ℚ w) (hn : w ∉ P) :
    ∃ D : Envelope P w, closure (D.F.geometricActions D.b) = coefficientActions (D.F.X D.b).w P := by
  obtain ⟨D, _, hi, _⟩ := exists_ordered_envelope P hw hn
  exact ⟨D, D.ordered_action_closure hw hi⟩

end
end ZilberPink.Coordinates.TubeModel

/-!
## A uniform index bound for the moving lift

The bound depends only on the set of punctures and a ceiling for the rank
of the moving system. The parameter families and marks may vary
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function Coordinates AffineLine RiemannCover Arithmetic
noncomputable section

theorem uniform_verticalLift (P : Finset ℂ) (K : ℕ) :
    ∃ C : ℕ, ∀ {B : Type} [TopologicalSpace B] {q r : ℕ} (F : Family B q) (b : B),
      (F.X b).P = P → F.RealizesTransport b →
      ∀ (V : Variation (model (F.X b).P) r), let x := RiemannCover.mark (F.X b).w
        (traceOrbit (complexAction x) (matrixTrace (V.dyadicPi x))).Finite →
          ∀ E : V.MonodromySplit (smooth _) x, E.s ≤ K →
            ∃ L : F.VerticalLift b V E, L.H.index ≤ C := by
  obtain ⟨A, _, N, hN⟩ := uniform_line_field P K
  refine ⟨3^(K*K)*N, ?_⟩
  intro B _ q r F b hp h V x hf E hs
  subst P
  let W := E.moving.variation
  have hm := (E.finite_dyadic_moving_iff (continuous_complexAction x)).mpr hf
  have hb := (hN x).2.2 _ hs W hm
  obtain ⟨ht, hd⟩ := h.orbit_bound F b W hm
  obtain ⟨L, hL⟩ := F.exists_bounded_verticalLift b V E ht
  refine ⟨L, hL.trans (Nat.mul_le_mul ?_ (hd.trans (hb.2.trans (hN x).2.1)))⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hs hs)

end
end ZilberPink.Energy.Characters.Family

namespace ZilberPink.Coordinates.TubeModel.Envelope
open Set Function AffineLine Energy.Characters RiemannCover Arithmetic Fuchsian.SpinSquare
noncomputable section

/-- For a fixed puncture set, the lifting index is bounded independently of
the algebraic mark, the envelope and the choice of the moving system. -/
theorem uniform_small (P : Finset ℂ) :
    ∃ C : ℕ, ∀ {w : ℂ}, IsAlgebraic ℚ w → ∀ (D : Envelope P w) {r : ℕ}
        (V : Variation (model (D.F.X D.b).P) r), let x := RiemannCover.mark (D.F.X D.b).w
      r ≤ 3 ∨ V.monodromyDimension x ≤ 5 → ∀ E : V.MonodromySplit (smooth _) x,
        ∃ L : D.F.VerticalLift D.b V E, L.H.index ≤ C := by
  obtain ⟨C, hC⟩ := Family.uniform_verticalLift P 9
  refine ⟨C, ?_⟩
  intro w hw D r V x h E
  have hf := h.elim (complex_orbit_le_three x V) (complex_orbit_dimension_le_five x V)
  apply hC D.F D.b D.center (D.realizesTransport hw) V hf E
  rcases h with h|h
  · have ht := E.E.space.finrank_le
    rw [E.E.finrank_space] at ht
    have hr : E.s ≤ r*r := by simpa using ht
    exact hr.trans (Nat.mul_le_mul h h)
  rw [E.rank_eq]
  omega

end
end ZilberPink.Coordinates.TubeModel.Envelope
