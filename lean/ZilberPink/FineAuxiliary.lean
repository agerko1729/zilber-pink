import ZilberPink.FineDiscrepancy
import ZilberPink.FineProbe
import ZilberPink.FineHeight
import ZilberPink.FineObstruction

/-!
# Polynomial-scale sheets for the interior comparison

The scale, selected coordinates and connection rows
are common to all orders. The analytic sheet, its
algebraic points and their relative height bounds
do not presuppose existence of measured packets.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))

local notation "b" => L.g ∘ L.q ∘ FrameTuple.base n r

structure FineData where
  j : Fin (Locus.dimension P.N.s) ↪ Fin ν
  κ : ℝ
  above : g < κ
  independent : IndependentResidue I u g (fun a => z a ∘ j)
  R : Jets.Rows n r
  valid : P.ValidRows R
  cost : ℕ → ℕ
  small : Subpower I cost u
  sheet : ∀ᶠ a in (I : Filter ℕ), Nonempty (P.N.FineSheet a j (fineRadius u κ a)) ∧
    P.N.AlgebraicRows a ∧ P.N.LiftBound a j (fineRadius u κ a) (cost a)
  discrepancy : ∀ C : ℝ, ∀ᶠ a in (I : Filter ℕ), ∀ w, P.N.OverFine κ j a w →
    ‖1-D.marking w‖ ≤ Real.exp (-C * fineScale u κ a)
  probes : ∀ T : X → Prop, M.Near x T → ∀ᶠ a in (I : Filter ℕ), ∀ w, P.N.OverFine κ j a w →
    T (b w) ∧ P.ProbeAt R a w

include hM hu hy in
theorem exists_fineData (hs : M.Smooth) : Nonempty P.FineData := by
  have hm (i) : Moderate I u g (fun a => z a i) := Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp (P.limit hu hy) i)
  obtain ⟨κ,hκ,h⟩ := P.exists_fine_discrepancy hu hy
  obtain ⟨j,hj,hb⟩ := P.N.fine_sheets_with_height hu hm P.gap
  obtain ⟨c,hc,hb⟩ := hb κ hκ
  obtain ⟨R,hR,hr⟩ := P.exists_rows_on_fine hM hu hy hs
  exact ⟨⟨j,κ,hκ,hj,R,hR,c,hc,hb,h j,hr j κ hκ⟩⟩

variable {P}

theorem FineData.algebraic_probe_avoiding (H : P.FineData) (T : X → Prop) (ht : M.Near x T) (C : ℝ) :
    ∀ᶠ a in (I : Filter ℕ), ∀ q : JetRing ν, q ∉ (P.N.prime a).asIdeal →
      ∃ w, P.N.OverFine H.κ H.j a w ∧ (∀ i, IsAlgebraic ℚ (w i)) ∧ eval w q ≠ 0 ∧
        ‖1-D.marking w‖ ≤ Real.exp (-C * fineScale u H.κ a) ∧ T (b w) ∧ P.ProbeAt H.R a w := by
  filter_upwards [H.sheet,H.discrepancy C,H.probes _ ht] with a h hd hp q hq
  obtain ⟨⟨F⟩,ha,_⟩ := h
  obtain ⟨v,hv,hq,ha⟩ := F.exists_algebraic_avoiding ha hq
  have hw : P.N.OverFine H.κ H.j a (F.lift v) := ⟨F,v,hv,rfl⟩
  exact ⟨F.lift v,hw,ha,hq,hd _ hw,hp _ hw⟩

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
