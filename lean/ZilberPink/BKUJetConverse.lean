import ZilberPink.BKUDescentComponents
import ZilberPink.BKURelativePatches

/-!
# When optima descend, no interior jet estimate is needed beyond patch existence
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

/-- Existence of charts with the specified arithmetic de Rham data,
without any comparison of their jets. -/
def HasArithmeticCharts (V : Variation M r) (A : Set X) : Prop :=
  ∀ x ∈ A, ∃ (d : ℕ) (L : M.ImmersedPlot (whole X) x d), Nonempty (V.ArithmeticPatch L)

theorem OptimumJetPatches.charts {Y : Subvariety X} (h : V.OptimumJetPatches Y) :
    V.HasArithmeticCharts (Y : Set X) := by
  intro x hx
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨_,d,L,D,_⟩ := h x hx I id hi (tendsto_id.mono_left hi) 0
  exact ⟨d,L,⟨D⟩⟩

theorem ArithmeticPatch.rankTest_of_finite {d : ℕ} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)
    (hM : M.StableOverAlgebraics) {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X}
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    {S : Set (Subvariety X)} (hf : S.Finite) (hd : ∀ Z ∈ S, Chow.DefinedOverAlgebraics M.chow (Z : Set X))
    {Z : ℕ → Subvariety X} (hz : ∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X) ∧ Z a ∈ S) :
    D.HasRankJetTest I u g y Z := by
  letI : Finite S := hf.to_subtype
  have he : ∀ᶠ a in (I : Filter ℕ), ∃ T : S, Z a = T.val := hz.mono fun a h => ⟨⟨Z a,h.2⟩,rfl⟩
  obtain ⟨T,ht⟩ := Ultrafilter.eventually_exists_iff.mp he
  obtain ⟨s,⟨P⟩⟩ := D.exists_representative hM hu hy
  have hT : ∀ᶠ a in (I : Filter ℕ), y a ∈ (T.val : Set X) := (hz.and ht).mono fun _ h => h.2 ▸ h.1.1
  refine ⟨s,P,?_⟩
  filter_upwards [P.component_inside hM hu hy (hd T.val T.property) hT,ht] with a hinc ha hlt
  rw [ha] at hlt
  exact (hlt.not_ge (V.domain_mono hinc)).elim

/-- In the converse comparison, the rank inequality triggering the
test is eventually false. This does not construct measured jets. -/
theorem HasArithmeticCharts.optimumJets {Y : Subvariety X} (hc : V.HasArithmeticCharts (Y : Set X))
    (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (h : FiniteWith V.data.e (fun Z => Chow.DefinedOverAlgebraics M.chow (Z : Set X)) (Y : Set X)) :
    V.OptimumJetPatches Y := by
  have he := optima_eq_of_descent hs h.2
  intro x hx I u _ hu k
  obtain ⟨d,L,⟨D⟩⟩ := hc x hx
  refine ⟨(k:ℝ)+1,d,L,D,lt_add_one _,fun Z y hy hz => ?_⟩
  apply D.rankTest_of_finite hM ⟨by positivity,hu⟩ hy h.1 h.2
  rw [← he] at hz
  exact hz.mono fun _ ha => ⟨ha.1,ha.2.2.elim id id⟩

end
end ZilberPink.Coordinates.Variation
