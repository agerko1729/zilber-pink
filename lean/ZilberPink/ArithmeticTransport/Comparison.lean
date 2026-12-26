import ZilberPink.ArithmeticTransport.GroundField
import ZilberPink.ArithmeticTransport.Loops
import ZilberPink.ArithmeticTransport.Specialization
import ZilberPink.TernaryRigidity.Convergence

/-!
# Arithmetic actions at generic parameters

One number field works for all generic points of a stable chart.
Any completed path transport conjugates the action images. At a rational
reference point one must also include the closed geometric action.
-/

/-!
## Arithmetic actions at two parameters of the same pointed family

The ground field works for the whole chart. We compare group images
on the completed fibers, using only the coordinate actions
-/

namespace ZilberPink.Energy.Characters.Family.ChartFamily
open Function Set Filter RiemannCover Coordinates
open scoped Topology
noncomputable section
variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n} (L : D.ChartFamily j)
    (hj : ∀ t, T.M.rep t j ≠ 0) (ht : T.M.StableOverAlgebraics)
include L hj ht

/-- Finitely many additional algebraic constants, for instance the
coordinates of reference points, can be put in the ground field. -/
theorem exists_number_field (A : Finset ℂ) (hA : ∀ c ∈ A, IsAlgebraic ℚ c) :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ (∀ c ∈ A, c ∈ E) ∧ D.ChartOver j E := by
  obtain ⟨S, hS, hs⟩ := L.algebraic_parameters hj ht
  let F := S ∪ A
  have hF : ∀ c ∈ F, IsAlgebraic ℚ c := fun c h => (Finset.mem_union.mp h).elim (hS c) (hA c)
  let E := IntermediateField.adjoin ℚ (F : Set ℂ)
  have he : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun c hc => (hF _ hc).isIntegral
  have hh (c) (h : c ∈ F) : c ∈ E := IntermediateField.subset_adjoin ℚ _ h
  exact ⟨E, he, fun c h => hh _ (Finset.mem_union_right _ h),
    fun σ h => hs σ (fun c hc => h c (hh _ (Finset.mem_union_left _ hc)))⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {y z : T.M.Points}

theorem contains_geometric (hy : T.M.arithmeticClosure {T.M.value y} = univ) :
    D.ContainsGeometric y (D.parameterGroup j E y) := by
  intro a ha
  rw [L.action_closure (hj _) ht hy] at ha
  obtain ⟨σ,⟨hp, he⟩, hh⟩ := ha
  refine ⟨σ,⟨fun c hc => ?_, funext fun i => hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩,
    DFunLike.coe_injective hh.symm⟩
  have ha : IsAlgebraic ℚ c := ((IsIntegral.of_finite ℚ (⟨c, hc⟩ : E)).map E.val).isAlgebraic
  exact he ⟨c, mem_algebraicClosure_iff.mpr ha⟩

variable (hE : D.ChartOver j E)
include hE

theorem match_parameters
    (hz : T.M.arithmeticClosure {T.M.value z} = univ ∨ ∀ i, T.M.chart j (T.M.value z) i ∈ E) :
    ∀ s ∈ D.parameterGroup j E y, ∃ σ ∈ D.parameterGroup j E z, D.CarriesLabels y z s σ := by
  intro s hs
  obtain ⟨σ, hσ, he⟩ := ChartOver.lift z hE hj s.val hs.1 hz
  obtain ⟨H⟩ := hE s.val hs.1
  obtain ⟨K⟩ := hE σ.val hσ.1
  exact ⟨σ, hσ, L.paired_labels hj ht H K (H.fixed_point hs.2 hj) (K.fixed_point hσ.2 hj)
    (fun c hc => (he c hc).symm)⟩

/-- Completed transport conjugates the arithmetic action images at two
generic parameters over a common number field. -/
theorem compares (τ : D.LoopTransport y z)
    (hy : T.M.arithmeticClosure {T.M.value y} = univ) (hz : T.M.arithmeticClosure {T.M.value z} = univ) :
    τ.Compares (D.parameterGroup j E y) (D.parameterGroup j E z) := by
  refine τ.compares _ _ (L.contains_geometric hj ht hy) (L.contains_geometric hj ht hz)
    (L.match_parameters hj ht hE (.inl hz)) ?_
  intro σ hs
  obtain ⟨s, hs, he⟩ := L.match_parameters hj ht hE (.inl hy) σ hs
  exact ⟨s, hs, he.symm⟩

/-- At a rational reference fiber one also needs the whole geometric group. -/
theorem decomposition (τ : D.LoopTransport y z)
    (hy : ∀ i, T.M.chart j (T.M.value y) i ∈ E) (hz : T.M.arithmeticClosure {T.M.value z} = univ)
    (a : MulAut (Completed (D.X z).w)) :
    a ∈ (D.parameterGroup j E z).map (profiniteAction (D.X z).w) ↔
      ∃ s ∈ D.parameterGroup j E y, ⇑(a * (MulAut.congr τ.completed (profiniteAction (D.X y).w s))⁻¹)
        ∈ closure (D.geometricActions z) := by
  refine τ.decomposition _ _ (L.contains_geometric hj ht hz) (L.match_parameters hj ht hE (.inl hz)) ?_ a
  intro σ hs
  obtain ⟨s, hs, he⟩ := L.match_parameters hj ht hE (.inr hy) σ hs
  exact ⟨s, hs, he.symm⟩

end
end ZilberPink.Energy.Characters.Family.ChartFamily

/-!
## Finiteness over a number field and a parameter tuple

The subgroup fixes a finite list of complex numbers, including a rational
basis for the number field. Finiteness of its orbit isolates each ordinary
trace under sufficiently small marked field stabilizers
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function Filter Coordinates AffineLine RiemannCover Arithmetic Trace
open scoped Topology
noncomputable section
variable {T : ModelObj} {q r : ℕ} (D : Family T.M.Points q) (j : Fin T.n)
    (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (y : T.M.Points)
local notation "w" => Plane.w (D.X y)

theorem eventual_parameter : ∀ᶠ σ in fixing w, σ ∈ D.parameterGroup j E y := by
  classical
  let b := Module.finBasis ℚ E
  let v := T.M.chart j (T.M.value y)
  refine ⟨Finset.univ.image (fun i => (b i).val) ∪ Finset.univ.image v, fun σ h => ?_⟩
  have he : σ.val.toRingHom.toRatAlgHom.toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact ⟨fun a ha => DFunLike.congr_fun he ⟨a, ha⟩,
    funext fun i => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

theorem finite_parameter_iff (V : Variation (model (D.X y).P) r) :
    (D.fieldOrbit y (D.parameterGroup j E y) (character V w)).Finite ↔
      FullOrbit V (RiemannCover.mark w) := by
  let x := RiemannCover.mark w
  let χ := character V w
  let S := D.fieldOrbit y (D.parameterGroup j E y) χ
  constructor
  · intro hs
    apply finite_of_eventual_words V x
    intro g
    let a := eta _ g
    let U := (fun ψ => ψ a) '' S
    have hc : IsClosed (U \ {χ a}) := ((hs.image _).subset diff_subset).isClosed
    have hu : χ a ∉ U \ {χ a} := fun h => h.2 rfl
    have ht := (continuous_character V w).continuousAt.tendsto.comp (tendsto_action_fixing w a)
    filter_upwards [D.eventual_parameter j E y, ht.eventually (hc.isOpen_compl.eventually_mem hu)] with σ hσ h
    by_contra hn
    exact h ⟨⟨_,⟨⟨σ, hσ⟩, rfl⟩, rfl⟩, hn⟩
  intro hf
  refine (hf.image (fun ψ => ψ ∘ (planeEquiv x).symm)).subset ?_
  rintro _ ⟨σ, rfl⟩
  refine ⟨_, mem_range_self σ.val, funext fun a => ?_⟩
  change χ (profiniteAction w σ.val (planeEquiv x ((planeEquiv x).symm a))) =
    χ (profiniteAction w σ.val a)
  rw [MulEquiv.apply_symm_apply]

end
end ZilberPink.Energy.Characters.Family

/-!
## Arithmetic orbits of the specified trace functions
-/

namespace ZilberPink.Energy.Characters.Family
open Function Set RiemannCover Coordinates AffineLine Trace
open private ordinary_cast from ZilberPink.FamilyComparison.Comparison
noncomputable section
variable {B : Type} [TopologicalSpace B] {q k r : ℕ} {D : Family B q}
    {y z : B} {V : Variation (model (D.X y).P) k} {W : Variation (model (D.X z).P) r}

theorem TraceJoined.completed (h : D.TraceJoined V W) :
    ∃ τ : D.LoopTransport y z, character W (D.X z).w ∘ τ.completed = character V (D.X y).w := by
  obtain ⟨τ, he⟩ := D.transport_of_joined h
  refine ⟨τ, funext (completed_ext ((continuous_character W _).comp τ.continuous) (continuous_character V _) ?_)⟩
  intro a
  rw [comp_apply, τ.completed_eta, ordinary_cast, ordinary_cast]
  exact congrArg (fun t : ℤ => (t : ℚ_[2])) (congrFun he a)

end
end ZilberPink.Energy.Characters.Family

namespace ZilberPink.Energy.Characters.Family.ChartFamily
open Function Set RiemannCover Coordinates AffineLine
noncomputable section
variable {T : ModelObj} {q : ℕ} {D : Family T.M.Points q} {j : Fin T.n}
    (L : D.ChartFamily j) (hj : ∀ t, T.M.rep t j ≠ 0) (ht : T.M.StableOverAlgebraics)
include L hj ht

/-- One number field works for every pair of generic fibers and every
completed path transport. This compares images on the fiber group. -/
theorem arithmetic_transport :
    ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ D.ChartOver j E ∧
      ∀ (y z : T.M.Points), T.M.arithmeticClosure {T.M.value y} = univ →
        T.M.arithmeticClosure {T.M.value z} = univ → ∀ τ : D.LoopTransport y z,
          τ.Compares (D.parameterGroup j E y) (D.parameterGroup j E z) := by
  obtain ⟨E, he, _, hE⟩ := L.exists_number_field hj ht ∅ (by simp)
  haveI := he
  exact ⟨E, he, hE, fun _ _ hy hz τ => L.compares hj ht hE τ hy hz⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (hE : D.ChartOver j E)
    {y z : T.M.Points} (hy : T.M.arithmeticClosure {T.M.value y} = univ)
    (hz : T.M.arithmeticClosure {T.M.value z} = univ)
    {k r : ℕ} {V : Variation (model (D.X y).P) k} {W : Variation (model (D.X z).P) r}

include hE hy hz in
theorem joined_orbits (h : D.TraceJoined V W) :
    ∃ τ : D.LoopTransport y z, character W (D.X z).w ∘ τ.completed = character V (D.X y).w ∧
      BijOn (fun f => f ∘ τ.completed)
        (D.fieldOrbit z (D.parameterGroup j E z) (character W (D.X z).w))
        (D.fieldOrbit y (D.parameterGroup j E y) (character V (D.X y).w)) := by
  obtain ⟨τ, he⟩ := h.completed
  have hc := (L.compares hj ht hE τ hy hz).orbit (character W (D.X z).w)
  rw [he] at hc
  refine ⟨τ, he, ?_, ?_, ?_⟩
  · exact fun f hf => hc ▸ mem_image_of_mem _ hf
  · intro f _ g _ h
    funext u
    obtain ⟨a, rfl⟩ := τ.completed.surjective u
    exact congrFun h a
  exact hc.symm.subset

include hE hy hz in
theorem joined_full_iff (h : D.TraceJoined V W) :
    FullOrbit W (RiemannCover.mark (D.X z).w) ↔ FullOrbit V (RiemannCover.mark (D.X y).w) := by
  obtain ⟨τ, he⟩ := h.completed
  have hf := (L.compares hj ht hE τ hy hz).finite_iff (character W (D.X z).w)
  rwa [he, D.finite_parameter_iff, D.finite_parameter_iff] at hf

end
end ZilberPink.Energy.Characters.Family.ChartFamily
