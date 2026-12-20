import ZilberPink.PointWitnessPoints
import ZilberPink.ZOGermGroup

/-!
# Testing one infinitesimal direction at a regular point
-/

namespace ZilberPink.Coordinates.PointWitness

open Set PointSeparator Tensor CMSweep AffinePrincipal AffinePrincipal.Incidence
noncomputable section
variable {S : ModelObj} {r d m k : ℕ} (V : Variation S.M r) (Y : Subvariety S.X) {x : S.X}

theorem persistent_iff {p : ℤ} {v : Word r m k → ℂ} (P : S.M.LocalPlot (Y : Set S.X) x d)
    (hi : IntegralVec v) (hn : v ≠ 0) (hp : HomogeneousWeight V.weight p v) :
    S.M.Near x (fun y => y ∈ (Y : Set S.X) → Balanced V.weight V.label (V.H x y) v) ↔
      lie (V.germGroup Y x x) ⊆ (directions v : Set (Mat r)) := by
  let G := rational_stabilizer hi hn
  have hd : directions v = lieSpace G := directions_eq G (detector hi hn)
  obtain ⟨y,_,hy,he,hg⟩ := V.germGroup_attained P (V.covers x)
  rw [hd,he]
  constructor
  · intro h
    have hh : V.GroupGerm Y x (stabilizer v) x := by
      refine (h.and (V.openPatch x x (V.covers x))).mono fun z hz hz' => ⟨hz.2,?_⟩
      exact pointGroup_le _ _ _ G ((torus_iff (V.polarized x z hz.2) hi hn).mpr ⟨p,hi,hz.1 hz',hp⟩)
    exact lieSpace_mono (V.markedGroup_rational hy) G (he ▸ V.germGroup_subset hh)
  intro h
  have hh := G.pointGroup_subset_of_lie (V.polarized x y hy).basis h
  have hm : S.M.Near x (fun z => z ∈ (Y : Set S.X) → z ∈ V.patch x ∧ V.markedGroup x z ⊆ stabilizer v) := hg.mono hh
  exact hm.mono fun z hz hz' => (detector hi hn).balanced_of_torus (V.polarized x z (hz hz').1)
    ((torus_le_pointGroup _ _ _).trans (hz hz').2)

/-- One matrix in the generic Lie space of the germ moves the tensor line. -/
def Moves (F : Finset (ℕ × ℕ)) (H : ℝ) (x : S.X) : Prop :=
  ∃ (m k : ℕ) (p : ℤ) (v : Word r m k → ℂ), (m,k) ∈ F ∧
    v ∈ hodgeVectors V.weight V.label (V.H x x) m k p ∧ v ≠ 0 ∧
    (∃ T ∈ lie (V.germGroup Y x x), T ∉ directions v) ∧ (pair m k (V.Q x) v v).re ≤ H

theorem moves_iff {F : Finset (ℕ × ℕ)} {H : ℝ} (P : S.M.LocalPlot (Y : Set S.X) x d) :
    Moves V Y F H x ↔ HasExtraIn V Y F H x := by
  constructor
  · rintro ⟨m,k,p,v,hf,hv,hn,ht,hH⟩
    exact ⟨m,k,p,v,hf,hv,hn,fun hh => not_subset.mpr ht ((persistent_iff V Y P hv.1 hn hv.2.2).mp hh),hH⟩
  rintro ⟨m,k,p,v,hf,hv,hn,ht,hH⟩
  exact ⟨m,k,p,v,hf,hv,hn,not_subset.mp (fun hh => ht ((persistent_iff V Y P hv.1 hn hv.2.2).mpr hh)),hH⟩

def TestsSmooth (T : Set S.X) : Prop :=
  ∃ (F : Finset (ℕ × ℕ)) (H : ℝ), ∀ x ∈ T, Nonempty (S.M.ImmersedPlot Y x (Order.height Y).toNat) → Moves V Y F H x

theorem testsSmooth_of_covers {T : Set S.X} (h : Covers V Y T) : TestsSmooth V Y T := by
  obtain ⟨F,H,h⟩ := h
  exact ⟨F,H,fun x hx ⟨P⟩ => (moves_iff V Y P.toLocalPlot).mpr (h x hx)⟩

theorem not_dense_of_smooth {T : Set S.X} (ht : T ⊆ (Y : Set S.X)) (h : TestsSmooth V Y T) :
    ¬(Y : Set S.X) ⊆ closure T := by
  obtain ⟨F,H,h⟩ := h
  obtain ⟨D,hD,hn,hd⟩ := nonDenseIn V Y F H
  obtain ⟨E,hE,he,hP⟩ := S.M.generic_immersedPlot Y
  have hh := Legendre.TriangleCusp.bounds_join ⟨hD,hn⟩ ⟨hE,he⟩
  refine fun ha => hh.2 (ha.trans (closure_minimal ?_ hh.1))
  intro x hx
  by_cases h' : x ∈ E
  · exact Or.inr h'
  obtain ⟨P⟩ := hP x (ht hx) h'
  exact Or.inl (hd x (ht hx) ((moves_iff V Y P.toLocalPlot).mp (h x hx ⟨P⟩)))

def ArithmeticDirections : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0) (W : WeightedVariation (openObj q hq).M 1) (Y : Subvariety (openObj q hq).X),
    Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Y : Set _) → TestsSmooth W.V Y (arithmeticPoints W.V Y)

def LossDirections (hs : S.M.StableOverAlgebraics) (W : Variation S.M r) : Prop :=
  ∀ Y, W.data.p Y = sdim Y → TestsSmooth W Y (lostRank hs W Y)

theorem arithmeticDirections_iff : ArithmeticDirections ↔ ArithmeticPointBound := by
  constructor
  · intro h d q hq W Y ha
    have hn := not_dense_of_smooth W.V Y (fun _ hx => hx.1) (h d q hq W Y ha)
    exact ⟨_,isClosed_closure,hn,fun x hx ha ht => subset_closure ⟨hx,ha,ht⟩⟩
  exact fun h d q hq W Y ha => testsSmooth_of_covers W.V Y (arithmeticWitnesses_iff.mpr h d q hq W Y ha)

theorem rationalPointTest_iff_directions : RationalPointTest ↔ ArithmeticDirections ∧ MovingComparison LossDirections := by
  constructor
  · intro h
    refine ⟨arithmeticDirections_iff.mpr (arithmetic_of_points h),?_⟩
    intro d q hq B W z hf hr hn h₁ h₂ h₃ h₄ Y hy
    exact testsSmooth_of_covers W.V Y ((PointWitness.rationalPointTest_iff.mp h).2 d q hq W z hf hr hn h₁ h₂ h₃ h₄ Y hy)
  rintro ⟨ha,h⟩
  refine rationalPointTest_iff_loss.mpr ⟨arithmeticDirections_iff.mp ha,?_⟩
  intro d q hq B W z hf hr hn h₁ h₂ h₃ h₄ Y hy
  exact not_dense_of_smooth W.V Y (fun _ hx => hx.1.1) (h d q hq W z hf hr hn h₁ h₂ h₃ h₄ Y hy)

end
end ZilberPink.Coordinates.PointWitness
