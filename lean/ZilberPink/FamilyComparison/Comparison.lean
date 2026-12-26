import ZilberPink.CharacterSlideGroup
import ZilberPink.FamilyComparison.ConjugatePath
import ZilberPink.FamilyComparison.Covers
import ZilberPink.FamilyComparison.FieldAction
import ZilberPink.FamilyComparison.GenericLoop
import ZilberPink.GaloisMarkCharacter
import ZilberPink.LowFamilyLift
import ZilberPink.RiemannArithmeticProfinite
import ZilberPink.TubeEnvelopeDefs

/-!
# Closure of the geometric actions at a generic parameter

For an arithmetic chart family this closure consists exactly of the actions fixing
the parameter coordinates and all algebraic numbers. We use pointwise convergence.
-/

namespace ZilberPink.Energy.Characters.Family

open Set Function PathCover Coordinates RiemannCover
open Fuchsian.Infinitesimal.Equations.Filtered.Exceptional (deleted)
open scoped unitInterval
noncomputable section

variable {T : ModelObj} {q : ℕ} (F : Family T.M.Points q) (j : Fin T.n)

/-- In a single affine chart the punctures are coordinate functions, and
the marked section is polynomial and commutes with arithmetic automorphisms. -/
structure ChartFamily where
  sites : Fin q → Fin T.n
  poles : ∀ b, deleted sites (T.M.chart j (T.M.value b)) = (F.X b).P
  sectionValue : Vec T.n → ℂ
  polynomial : AffineTest.Expression sectionValue
  stable : ∀ φ : ArithmeticAut, ∀ v, sectionValue (φ ∘ v) = φ (sectionValue v)
  marks : ∀ b, sectionValue (T.M.chart j (T.M.value b)) = (F.X b).w.val

namespace ChartFamily
variable {F j} (L : ChartFamily F j) {b : T.M.Points}

local notation "v" => T.M.chart j (T.M.value b)
local notation "w" => Plane.w (F.X b)

include L

theorem base_of_fixed (φ : ArithmeticAut) (hv : φ ∘ v = v) : φ.toRingEquiv ∈ baseAut w := by
  have he : φ.toRingEquiv ∘ v = v := hv
  refine ⟨?_, fun z => ?_⟩
  · change φ (F.X b).w.val = (F.X b).w.val
    rw [←L.marks b,←L.stable, hv]
  simpa only [he, L.poles] using Moments.deleted_map_iff L.sites v φ.toRingEquiv z

variable {n m d : ℕ} (a : Moments.Base d n m (F.X b).P) (M : Model (F.X b).P n)

variable {H' : Path b b → ArithmeticAut → Prop}

theorem labeled_path_of (hM : range M.F.pos = Moments.locus a)
    (ha : ∀ y : Moments.Labels n m (M.layer w) → ℂ,
      let S := Moments.labeledData L.sites L.sectionValue d n m (M.layer w)
      Sum.elim v y ∈ S → ∃ (γ : Path b b) (r : I → Moments.Labels n m (M.layer w) → ℂ) (φ : ArithmeticAut),
        H' γ φ ∧ Continuous r ∧ r 0 = y ∧ r 1 = φ ∘ y ∧
        ∀ t, Sum.elim (T.M.chart j (T.M.value (γ t))) (r t) ∈ S) :
    ∃ (γ : Path b b) (A : C(I, Moments.Param n m)) (φ : ArithmeticAut), H' γ φ ∧
      (∀ t, A t ∈ Moments.Good d (F.X (γ t)).P) ∧ A 0 = a.val ∧ A 1 = φ ∘ a.val ∧
      ∀ i : M.layer w, ∃ u : C(I, Vec n), (∀ t, Moments.Satisfies (A t) (F.X (γ t)).w.val (u t)) ∧
        u 0 = M.F.v i.val ∧ u 1 = φ ∘ M.F.v i.val := by
  let y : Moments.Labels n m (M.layer w) → ℂ := Sum.elim a.val (fun p => M.F.v p.1.val p.2)
  let S := Moments.labeledData L.sites L.sectionValue d n m (M.layer w)
  have hy : Sum.elim v y ∈ S := by
    change a.val ∈ Moments.Good d (deleted L.sites v) ∧
      ∀ i : M.layer w, Moments.Satisfies a.val (L.sectionValue v) (M.F.v i.val)
    rw [L.poles, L.marks]
    refine ⟨a.property, fun i => ?_⟩
    have hi : M.F.pos i.val ∈ Moments.locus a := hM ▸ mem_range_self i.val
    have hh : Moments.Satisfies a.val (M.π i.val).val (M.F.v i.val) := hi.2
    rwa [show M.π i.val = w from i.property] at hh
  obtain ⟨γ, r, φ, hγ, hc, h₀, h₁, hu⟩ := ha y hy
  let A : C(I, Moments.Param n m) := ⟨fun t k => r t (.inl k), continuous_pi fun k => (continuous_apply _).comp hc⟩
  let U (i : M.layer w) : C(I, Vec n) :=
    ⟨fun t k => r t (.inr (i, k)), continuous_pi fun k => (continuous_apply _).comp hc⟩
  have hh t : A t ∈ Moments.Good d (F.X (γ t)).P ∧
      ∀ i : M.layer w, Moments.Satisfies (A t) (F.X (γ t)).w.val (U i t) := by
    rw [←L.marks,←L.poles]
    exact hu t
  refine ⟨γ, A, φ, hγ, fun t => (hh t).1, funext fun k => congrFun h₀ (.inl k),
    funext fun k => congrFun h₁ (.inl k), fun i => ?_⟩
  exact ⟨U i, fun t => (hh t).2 i, funext fun k => congrFun h₀ (.inr (i, k)),
    funext fun k => congrFun h₁ (.inr (i, k))⟩

theorem labeled_path (hj : T.M.rep (T.M.value b) j ≠ 0)
    (hg : T.M.arithmeticClosure {T.M.value b} = univ)
    (hM : range M.F.pos = Moments.locus a) (g : FundamentalGroup T.M.Points b) :
    ∃ (γ : Path b b) (A : C(I, Moments.Param n m)) (φ : ArithmeticAut),
      FundamentalGroup.fromPath (.mk γ) = g ∧ φ ∘ v = v ∧
      (∀ t, A t ∈ Moments.Good d (F.X (γ t)).P) ∧ A 0 = a.val ∧ A 1 = φ ∘ a.val ∧
      ∀ i : M.layer w, ∃ u : C(I, Vec n), (∀ t, Moments.Satisfies (A t) (F.X (γ t)).w.val (u t)) ∧
        u 0 = M.F.v i.val ∧ u 1 = φ ∘ M.F.v i.val := by
  let H := fun (γ : Path b b) (φ : ArithmeticAut) => FundamentalGroup.fromPath (.mk γ) = g ∧ φ ∘ v = v
  obtain ⟨γ, A, φ, hh, h⟩ := L.labeled_path_of a M hM (H':=H) (by
    intro y S hy
    obtain ⟨γ, r, φ, hγ, hc, h₀, h₁, hv, hu⟩ := T.M.generic_loop_data T.smooth hj hg
      (Moments.labeledData_test _ _ L.polynomial) (Moments.labeledData_stable _ _ L.stable) y hy g
    exact ⟨γ, r, φ,⟨hγ, hv⟩, hc, h₀, h₁, hu⟩)
  exact ⟨γ, A, φ, hh.1, hh.2, h⟩

end ChartFamily
end
end ZilberPink.Energy.Characters.Family

/-!
## Geometric action at a generic parameter

One field automorphism realizes the entire completed action of a
given loop. No compatibility between the witnesses for different loops is asserted
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function PathCover Coordinates RiemannCover Trace
noncomputable section
variable {T : ModelObj} {q : ℕ} {F : Family T.M.Points q} {j : Fin T.n} {b : T.M.Points}
local notation "v" => T.M.chart j (T.M.value b)
local notation "w" => Plane.w (F.X b)

namespace ChartFamily

theorem poles_subset (L : ChartFamily F j) : (F.X b).P ⊆ Finset.univ.image v := by
  rw [←L.poles b]
  rintro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image_of_mem _ (Finset.mem_univ (L.sites i))

variable (L : ChartFamily F j)
    (hj : T.M.rep (T.M.value b) j ≠ 0) (hg : T.M.arithmeticClosure {T.M.value b} = univ)
include L hj hg

/-- The automorphism fixes all chart coordinates and the algebraic numbers.
It may depend on the parameter loop. -/
theorem realizes (g : FundamentalGroup T.M.Points b) :
    ∃ σ : baseAut w, fixesParameters w (Finset.univ.image v) σ ∧
      ∀ a, profiniteAction w σ a = completedMap (F.action b g).toMonoidHom a := by
  apply whole_action _ _ _ L.poles_subset
  intro N
  apply Moments.finite_quotient
  intro d n m a M _ hM i
  obtain ⟨γ, A, φ, hγ, hφ, hu, h₀, h₁, hr⟩ := L.labeled_path a M hj hg hM g⁻¹
  let σ : baseAut w := ⟨φ.toRingEquiv, L.base_of_fixed φ hφ⟩
  refine ⟨σ⁻¹,⟨?_, fun c => φ.symm.commutes c⟩, fun t => ?_⟩
  · intro c hc
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc
    change φ.symm (v k) = v k
    exact φ.symm_apply_eq.mpr (congrFun hφ k).symm
  have h := F.moment_transport γ hM A hu σ h₀ h₁ hr i t
  rw [hγ, inv_inv] at h
  exact h

end ChartFamily

open AffineLine Arithmetic
variable {B : Type} [TopologicalSpace B] {q' r : ℕ} (D : Family B q') (x : B)
local notation "markX" => RiemannCover.mark (Plane.w (D.X x))

def RealizesTransport : Prop :=
  ∀ g : FundamentalGroup B x, ∃ σ : baseAut (D.X x).w,
    ∀ a, profiniteAction (D.X x).w σ a = completedMap (D.action x g).toMonoidHom a

variable (V : Variation (model (D.X x).P) r)

/-- Bound the orbit of the ordinary integral character under all parameter
loops by the orbit of the dyadic character under the marked field action. -/
theorem RealizesTransport.orbit_bound (h : D.RealizesTransport x)
    (hf : (traceOrbit (complexAction markX) (matrixTrace (V.dyadicPi markX))).Finite) :
    D.FiniteHodgeOrbit x V ∧ (traceOrbit (D.action x) (D.hodgeTrace x V)).ncard ≤
      (traceOrbit (complexAction markX) (matrixTrace (V.dyadicPi markX))).ncard := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  let e := planeEquiv markX
  let R := fun χ : _ → ℚ_[2] => fun a : Loops (D.X x).w => ⌊(f (χ (e.symm (eta _ a)))).re⌋
  have hs : traceOrbit (D.action x) (D.hodgeTrace x V) ⊆
      R '' traceOrbit (complexAction markX) (matrixTrace (V.dyadicPi markX)) := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨σ, hσ⟩ := h g
    refine ⟨_, mem_range_self σ, funext fun a => ?_⟩
    change ⌊(f (character V (D.X x).w (profiniteAction (D.X x).w σ (e (e.symm (eta _ a)))))).re⌋ = _
    rw [e.apply_symm_apply, hσ]
    change ⌊(f (character V (D.X x).w (completedMap (D.action x g).toMonoidHom (eta (D.X x).G a)))).re⌋ = _
    rw [completedMap_eta, character_eta]
    rfl
  exact ⟨(hf.image R).subset hs,(ncard_le_ncard hs (hf.image R)).trans (ncard_image_le hf)⟩

theorem ChartFamily.realizesTransport (L : ChartFamily F j)
    (hj : T.M.rep (T.M.value b) j ≠ 0) (hg : T.M.arithmeticClosure {T.M.value b} = univ) :
    F.RealizesTransport b := by
  intro g
  obtain ⟨σ, _, hσ⟩ := L.realizes hj hg g
  exact ⟨σ, hσ⟩

end
end ZilberPink.Energy.Characters.Family

/-!
## Comparing geometric transport and coefficient fixing on the whole completion

Only the forward inclusion needs a generic parameter. The converse uses
stability of the base over the algebraic numbers. Closures are taken in
the space of all maps on the completion, with pointwise convergence
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function PathCover Coordinates RiemannCover Trace
open scoped Topology
noncomputable section
variable {T : ModelObj} {q : ℕ} {F : Family T.M.Points q} {j : Fin T.n} {b : T.M.Points}
local notation "v" => T.M.chart j (T.M.value b)
local notation "w" => Plane.w (F.X b)
local notation "Z" => Finset.univ.image (T.M.chart j (T.M.value b))

def geometricActions {B : Type} [TopologicalSpace B] (D : Family B q) (y : B) :
    Set (Completed (D.X y).w → Completed (D.X y).w) :=
  range fun g : FundamentalGroup B y => ⇑(completedMap (D.action y g).toMonoidHom)

namespace ChartFamily

variable (L : ChartFamily F j) (hj : T.M.rep (T.M.value b) j ≠ 0)
include L hj

theorem geometric_subset (hg : T.M.arithmeticClosure {T.M.value b} = univ) :
    closure (F.geometricActions b) ⊆ coefficientActions w Z := by
  refine closure_minimal ?_ (compact_coefficientActions _ _ L.poles_subset).isClosed
  rintro _ ⟨g, rfl⟩
  obtain ⟨σ, hσ, he⟩ := L.realizes hj hg g
  exact ⟨σ, hσ,(funext he).symm⟩

variable (ht : T.M.StableOverAlgebraics)
include ht

/-- One representative works simultaneously on every loop of the fiber
in the given finite quotient. -/
theorem quotient_transport {σ : baseAut w} (hσ : fixesParameters w Z σ)
    (N : FiniteIndexNormalSubgroup (Loops w)) :
    ∃ g : FundamentalGroup T.M.Points b, ∀ a : Loops w,
      (eta _ (F.action b g a)).val N = (profiniteAction w σ (eta _ a)).val N := by
  obtain ⟨n, M, i,⟨d, m, a, hM⟩, _, hN⟩ := Moments.quotient w N
  let φ : ArithmeticAut := AlgEquiv.ofRingEquiv (f := σ.val) hσ.2
  have hv : φ.symm ∘ v = v := by
    apply funext
    intro i
    apply φ.symm_apply_eq.mpr
    exact (hσ.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
  obtain ⟨γ, A, τ, rfl, hu, h₀, h₁, hr⟩ := L.labeled_path_of a M hM (H':=fun _ τ => τ = φ.symm) (by
    intro y S hy
    obtain ⟨γ, r, h⟩ := T.M.conjugate_loop_data ht hj (Moments.labeledData_test _ _ L.polynomial)
      (Moments.labeledData_stable _ _ L.stable) y hy φ.symm hv
    exact ⟨γ, r, φ.symm, rfl, h⟩)
  refine ⟨(FundamentalGroup.fromPath (.mk γ))⁻¹, fun t => hN _ _ ?_⟩
  simpa only [inv_inv] using F.moment_transport γ hM A hu σ⁻¹ h₀ h₁ hr i t

theorem coefficients_subset : coefficientActions w Z ⊆ closure (F.geometricActions b) := by
  rintro _ ⟨σ, hσ, rfl⟩
  apply closure_of_quotients _ (continuous_profiniteAction w σ)
  intro N
  obtain ⟨g, hg⟩ := L.quotient_transport hj ht hσ N
  refine ⟨_, mem_range_self g, completedMap_continuous (F.action b g).toMonoidHom, fun a => ?_⟩
  change _ = (completedMap (F.action b g).toMonoidHom (eta (F.X b).G a)).val N
  rw [completedMap_eta]
  exact (hg a).symm

theorem action_closure (hg : T.M.arithmeticClosure {T.M.value b} = univ) :
    closure (F.geometricActions b) = coefficientActions w Z :=
  (L.geometric_subset hj hg).antisymm (L.coefficients_subset hj ht)

end ChartFamily
end
end ZilberPink.Energy.Characters.Family

/-!
## Character orbits under geometric transport and coefficient fixing

Restriction to the dense ordinary group distinguishes continuous completed
characters. If either orbit is finite, taking the closure of the transport
actions adds no new characters
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function Arithmetic Trace RiemannCover Coordinates AffineLine
open scoped Topology
noncomputable section
variable {B : Type} [TopologicalSpace B] {q r : ℕ} (F : Family B q) (b : B)
variable (V : Variation (model (F.X b).P) r)
local notation "w" => Plane.w (F.X b)

private theorem ordinary_cast (g : Loops w) :
    character V w (eta _ g) = (F.hodgeTrace b V g : ℚ_[2]) := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  apply f.injective
  rw [character_eta, map_intCast, F.hodgeTrace_fiber]
  exact (CharacterSlide.character_cast V w g).symm

theorem finite_iff_coefficient_orbit {Z : Finset ℂ}
    (he : closure (F.geometricActions b) = coefficientActions w Z) :
    let A := (fun f => character V w ∘ f) '' coefficientActions w Z
    (F.FiniteHodgeOrbit b V ↔ A.Finite) ∧
      (A.Finite → (traceOrbit (F.action b) (F.hodgeTrace b V)).ncard = A.ncard) := by
  let Q := fun f : Completed w → Completed w => character V w ∘ f
  let G := Q '' F.geometricActions b
  let H := traceOrbit (F.action b) (F.hodgeTrace b V)
  let A := Q '' coefficientActions w Z
  change (H.Finite ↔ A.Finite) ∧ (A.Finite → H.ncard = A.ncard)
  have hc : Continuous Q := continuous_pi fun t => (continuous_character V w).comp (continuous_apply t)
  have hl : G ⊆ A := image_mono (he ▸ subset_closure)
  have hu : A ⊆ closure G := by
    unfold A
    rw [←he]
    exact image_closure_subset_closure_image hc
  have eq (hg : G.Finite) : G = A := hl.antisymm (hg.isClosed.closure_eq ▸ hu)
  let R := fun χ : Completed w → ℚ_[2] => χ ∘ eta (Loops w)
  let I := fun (χ : Loops w → ℤ) t => (χ t : ℚ_[2])
  have hi : Injective I := fun _ _ e => funext fun t => Int.cast_injective (congrFun e t)
  have hr : InjOn R G := by
    have h (χ) (hχ : χ ∈ G) : Continuous χ := by
      obtain ⟨_,⟨g, rfl⟩, rfl⟩ := hχ
      exact (continuous_character V w).comp (completedMap_continuous _)
    exact fun _ hx _ hy e => (dense_eta (Loops w)).equalizer (h _ hx) (h _ hy) e
  have h : R '' G = I '' H := by
    unfold G H geometricActions traceOrbit
    rw [←range_comp,←range_comp,←range_comp]
    apply congrArg range
    funext g t
    change character V w (completedMap (F.action b g).toMonoidHom (eta (F.X b).G t)) = _
    rw [completedMap_eta, F.ordinary_cast]
    rfl
  have hf : H.Finite ↔ G.Finite := by
    constructor
    · intro hh
      exact (h.symm ▸ hh.image I).of_finite_image hr
    intro hg
    exact (h ▸ hg.image R).of_finite_image hi.injOn
  refine ⟨hf.trans ⟨fun hg => eq hg ▸ hg, fun ha => ha.subset hl⟩, fun ha => ?_⟩
  rw [← ncard_image_of_injective H hi,← h, hr.ncard_image, eq (ha.subset hl)]

end
end ZilberPink.Energy.Characters.Family
