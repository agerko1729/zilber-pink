import ZilberPink.BFGraph
import ZilberPink.BFList
import ZilberPink.CFArithmeticInputs

/-!
# Arithmetic inputs for pullbacks of a fixed variation

The parameter of an external power is allowed to vary over
all smooth stable models. Using the source itself as the
parameter, the graph of any tuple of equivariant regular
maps carries arithmetic closed inputs to arithmetic closed
inputs. Concatenation of lists makes this class of sums
closed under further external powers.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set Topology WeightedVariation

variable (B : ModelObj) {w : ℤ} (W : WeightedVariation B.M w)

/-- Test arithmetic closed subsets of all external powers
of one fixed variation with a smooth stable parameter. -/
def ArithmeticJointFinite : Prop :=
  ∀ (D : ModelObj), D.M.StableOverAlgebraics → ∀ (i : ℕ) (A : Set (D.power B i).X),
    Chow.DefinedOverAlgebraics (D.power B i).M.chow A →
      (optima (D.joint B W i).V.data.e (inside A)).Finite

private theorem finite_of_closedEmbedding {S D : ModelObj} {f : S.X → D.X}
    (hf : S.M.RegularInCharts D.M f) (he : IsClosedEmbedding f)
    (U : WeightedVariation D.M w) {A : Set S.X} (hA : IsClosed A)
    (h : (optima U.V.data.e (inside (f '' A))).Finite) :
    (optima (pullback hf U).V.data.e (inside A)).Finite := by
  let d := D.label U.V.data.e
  have hg : (optima d (Graph.loci (closure (f '' A)))).Finite := by
    rw [(he.isClosedMap A hA).closure_eq, ← D.image_inside, optima_on_image]
    have hd : d ∘ D.sets = U.V.data.e := funext fun Z => D.label_apply _ Z
    rw [hd]
    exact h.image _
  have hu := Graph.finite_optima he.isEmbedding he.isClosed_range.isLocallyClosed hA hg
  have hd : d ∘ Graph.embedding he.isEmbedding = (pullback hf U).V.data.e := by
    funext Z
    change D.label U.V.data.e (hf.imageClosure Z : Set D.X) = _
    rw [D.label_apply]
    change U.V.data.a (hf.imageClosure Z) - sdim (hf.imageClosure Z) =
      (U.V.pullback hf).data.a Z - sdim Z
    rw [(U.V.pullback_ranks hf D.smooth Z).2, hf.sdim_imageClosure_eq_of_injOn Z he.injective.injOn]
  rwa [hd] at hu

variable (hB : B.M.StableOverAlgebraics)

private theorem finite_arithmetic_graph (h : B.ArithmeticJointFinite W)
    (S : ModelObj) (hS : S.M.StableOverAlgebraics) {i : ℕ} (f : Fin i → S.X → B.X)
    (hf : ∀ j, S.M.RegularInCharts B.M (f j))
    (he : ∀ j σ x, f j (hS.act σ x) = hB.act σ (f j x))
    {A : Set S.X} (hA : Chow.DefinedOverAlgebraics S.M.chow A) :
    (optima (sum (List.ofFn (fun j => pullback (hf j) W))).V.data.e (inside A)).Finite := by
  let u := S.powerMap S B id f
  have hu := S.isClosedEmbedding_powerMap_id B hf
  have hc := S.M.isClosed_of_described
    (Chow.described_of_definedOverAlgebraics (S.M.coordinates_pos (Classical.arbitrary S.X)) hA)
  have ha : Chow.DefinedOverAlgebraics (S.power B i).M.chow (u '' A) := by
    apply ((S.power_stable B hS hB i).definedOverAlgebraics_iff_invariant (hu.isClosedMap A hc)).mpr
    intro σ
    have hj : (S.power_stable B hS hB i).act σ ∘ u = u ∘ hS.act σ :=
      funext fun x => (S.powerMap_act S B (g := id) hS hS hB σ (fun _ => rfl) (fun j => he j σ) x).symm
    rw [← image_comp, hj, image_comp, hS.image_eq_of_definedOverAlgebraics hA σ]
  rw [← S.pullback_joint_powerMap S B W S.M.regular_id hf]
  exact finite_of_closedEmbedding _ hu _ hc (h S hS i _ ha)

/-- Each summand is the pullback of the fixed variation by
a regular map commuting with arithmetic automorphisms. -/
def ArithmeticPullbacks (S : ModelObj) (U : WeightedVariation S.M w) : Prop :=
  ∀ hS : S.M.StableOverAlgebraics, ∃ L : List (WeightedVariation S.M w), sum L = U ∧
    ∀ V ∈ L, ∃ (f : S.X → B.X) (hf : S.M.RegularInCharts B.M f),
      pullback hf W = V ∧ ∀ σ x, f (hS.act σ x) = hB.act σ (f x)

variable {B W hB} {S D : ModelObj} {U : WeightedVariation S.M w}

theorem ArithmeticPullbacks.of_pullback {f : S.X → B.X} (hf : S.M.RegularInCharts B.M f)
    (hS : S.M.StableOverAlgebraics) (he : ∀ σ x, f (hS.act σ x) = hB.act σ (f x)) :
    B.ArithmeticPullbacks W hB S (pullback hf W) := by
  intro _
  refine ⟨[pullback hf W], sum_singleton _, fun V hV => ?_⟩
  exact ⟨f, hf, (List.mem_singleton.mp hV).symm, he⟩

theorem ArithmeticPullbacks.pullback (h : B.ArithmeticPullbacks W hB S U) {g : D.X → S.X}
    (hg : D.M.RegularInCharts S.M g) (hD : D.M.StableOverAlgebraics) (hS : S.M.StableOverAlgebraics)
    (he : ∀ σ x, g (hD.act σ x) = hS.act σ (g x)) :
    B.ArithmeticPullbacks W hB D (WeightedVariation.pullback hg U) := by
  intro _
  obtain ⟨L, rfl, hL⟩ := h hS
  refine ⟨_, (pullback_sum hg L).symm, fun V hV => ?_⟩
  obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hV
  obtain ⟨f, hf, rfl, hf'⟩ := hL T hT
  exact ⟨f ∘ g, hf.comp hg, rfl, fun σ x => (congrArg f (he σ x)).trans (hf' σ (g x))⟩

theorem ArithmeticPullbacks.sum {L : List (WeightedVariation S.M w)}
    (h : ∀ U ∈ L, B.ArithmeticPullbacks W hB S U) :
    B.ArithmeticPullbacks W hB S (WeightedVariation.sum L) := by
  intro hS
  induction L with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons U L ih =>
    obtain ⟨K, hk, hK⟩ := h U (List.mem_cons_self ..) hS
    obtain ⟨J, hj, hJ⟩ := ih (fun V hV => h V (List.mem_cons_of_mem _ hV))
    refine ⟨K ++ J, by rw [sum_append, hk, hj]; rfl, fun V hV => ?_⟩
    exact (List.mem_append.mp hV).elim (hK V) (hJ V)

theorem ArithmeticPullbacks.joint (h : B.ArithmeticPullbacks W hB S U)
    (hD : D.M.StableOverAlgebraics) (hS : S.M.StableOverAlgebraics) (i : ℕ) :
    B.ArithmeticPullbacks W hB (D.power S i) (D.joint S U i) := by
  apply ArithmeticPullbacks.sum
  intro V hV
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hV
  exact h.pullback (D.slot_regular S i j) (D.power_stable S hD hS i) hS
    (fun σ => D.slot_act S hD hS i σ j)

theorem ArithmeticPullbacks.finiteOptima (h : B.ArithmeticPullbacks W hB S U)
    (hS : S.M.StableOverAlgebraics) (hb : B.ArithmeticJointFinite W) : U.V.FiniteOptima := by
  have hp : ClosedUnderPowers (B.ArithmeticPullbacks W hB) :=
    fun _ _ hT hu _ hD => hu.joint hD hT _
  apply (finiteOptima_iff_arithmetic _ hp).mpr _ S U hS h
  intro T V hT hV A hA
  obtain ⟨L, rfl, hL⟩ := hV hT
  choose f hf he ha using fun j : Fin L.length => hL (L.get j) (L.get_mem j)
  have hl : List.ofFn (fun j => WeightedVariation.pullback (hf j) W) = L := by
    simp only [he, List.ofFn_get]
  rw [← hl]
  exact finite_arithmetic_graph B W hB hb T hT f hf ha hA

theorem ArithmeticPullbacks.id (hB : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w) :
    B.ArithmeticPullbacks W hB B W :=
  ArithmeticPullbacks.of_pullback B.M.regular_id hB (fun _ _ => rfl)

theorem ArithmeticJointFinite.joint (h : B.ArithmeticJointFinite W)
    (hB : B.M.StableOverAlgebraics) (hD : D.M.StableOverAlgebraics) (i : ℕ) :
    (D.joint B W i).V.FiniteOptima :=
  ((ArithmeticPullbacks.id hB W).joint hD hB i).finiteOptima (D.power_stable B hD hB i) h

end ZilberPink.Coordinates.ModelObj
