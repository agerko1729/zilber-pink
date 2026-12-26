import ZilberPink.Spectrum.FamilyExtension
import Mathlib.Topology.MetricSpace.Completion

/-!
# Ultralimits of compatible spectral evaluations

Each coordinate ranges over a compact spectrum. Its value at a
nonzero tensor is at least one, so taking the logarithm preserves
convergence. The limit satisfies all the compatibility identities.
-/

namespace ZilberPink.Spectrum
open Tensor Filter
noncomputable section
variable {mode : OrderKind}
variable {J X Y K : Type*} [Field K] [NumberField K]

@[simp] theorem Config.move_pair (f : X → Y) (a b : X) :
    Config.move f (Config.pair a b) = Config.pair (f a) (f b) := by
  apply congrArg Config.of
  funext i
  cases i <;> rfl

namespace SpectralFamily

def scale {V : Config Y → ℝ} (G : SpectralFamily K mode V) (r : ℝ) :
    SpectralFamily K mode (fun C => r * V C) where
  eval := G.eval
  mono := G.mono
  compatible C D p hp x := by rw [mul_assoc, mul_assoc, G.compatible C D p hp x]

def pull {W : Config Y → ℝ} (F : SpectralFamily K mode W) (f : X → Y) :
    SpectralFamily K mode (W ∘ Config.move f) where
  eval C := F.eval (C.move f)
  mono C := F.mono (C.move f)
  compatible C D p hp x := F.compatible (C.move f) (D.move f) p
    (by change f ∘ C.point = (f ∘ D.point) ∘ p; rw [hp, Function.comp_assoc]) x

@[simp] theorem prices_pull {W : Config Y → ℝ} (F : SpectralFamily K mode W) (f : X → Y)
    (C : Config X) (x : Tensor C.leg K) : (F.pull f).prices C x = F.prices (C.move f) x := rfl

private theorem compact_limit [TopologicalSpace Y] (U : Ultrafilter J) {s : Set Y}
    (hs : IsCompact s) (f : J → Y) (hf : ∀ i, f i ∈ s) :
    ∃ y ∈ s, Tendsto f U (nhds y) :=
  hs.ultrafilter_le_nhds' (U.map f) (Ultrafilter.mem_map.mpr (Eventually.of_forall hf))

theorem ultralimit (U : Ultrafilter J) (W : J → Config X → ℝ)
    (F : ∀ i, SpectralFamily K mode (W i)) (h : ∀ i C, W i C ∈ Set.Icc 0 1) :
    ∃ (W' : Config X → ℝ) (G : SpectralFamily K mode W'), (∀ C, W' C ∈ Set.Icc 0 1) ∧
      (∀ C, Tendsto (fun i => W i C) U (nhds (W' C))) ∧
      ∀ C x, Tendsto (fun i => (F i).prices C x) U (nhds (G.prices C x)) := by
  choose V hV ht using fun C => compact_limit U isCompact_Icc (fun i => W i C) (fun i => h i C)
  have hs (C : Config X) : ∃ g : Tensor C.leg K →+* ℝ, MonotoneMap mode.rel g ∧
      ∀ x, Tendsto (fun i => (F i).prices C x) U (nhds (V C * Real.log (g x))) := by
    obtain ⟨_, ⟨g, hg, rfl⟩, hl⟩ := compact_limit U mode.bounded.compact_spectrum
      (fun i => ⇑((F i).eval C)) (fun i => ⟨(F i).eval C, (F i).mono C, rfl⟩)
    refine ⟨g, hg, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx, prices]
    have hp : 0 < g x := zero_lt_one.trans_le (by simpa using hg _ _ (mode.bounded.one hx))
    exact (ht C).mul ((tendsto_pi_nhds.mp hl x).log hp.ne')
  choose g hg hl using hs
  refine ⟨V, ⟨g, hg, ?_⟩, hV, ht, hl⟩
  intro C D p hp x
  exact tendsto_nhds_unique_of_eventuallyEq (hl C x) (hl D (place p x))
    (Eventually.of_forall fun i => (F i).compatible C D p hp x)

end SpectralFamily
end
end ZilberPink.Spectrum

/-!
## Extending a spectral family to the metric completion

Approximate each point by a sequence from the original space.
For points in the image we can take a constant sequence. Different
representatives of such a point have distance zero, so transport
preserves the price even before taking the ultralimit.
-/

namespace ZilberPink.Spectrum.SpectralFamily
open Tensor Filter UniformSpace
noncomputable section
variable {mode : OrderKind}
variable {X K : Type*} [PseudoMetricSpace X] [Field K] [NumberField K]

private theorem approximate (y : Completion X) :
    ∃ v : ℕ → X, Tendsto (fun n => (v n : Completion X)) atTop (nhds y) ∧
      ∀ (x : X), (x : Completion X) = y → ∀ n, dist (v n) x = 0 := by
  by_cases hy : ∃ x : X, (x : Completion X) = y
  · obtain ⟨z, rfl⟩ := hy
    refine ⟨fun _ => z, tendsto_const_nhds, fun x hx _ => ?_⟩
    rw [← Completion.dist_eq, hx, dist_self]
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe y)
  choose v hv using hz
  refine ⟨v, ?_, fun x hx => (hy ⟨x, hx⟩).elim⟩
  simpa only [hv] using ht

variable {W : Config X → ℝ} (F : SpectralFamily K mode W) (hW : ∀ C, W C ∈ Set.Icc 0 1)
  (hd : ∀ a b, W (Config.pair a b) = dist a b)
include hW hd

private theorem prices_dist_zero (C : Config X) (f : C.leg → X) (h : ∀ i, dist (f i) (C.point i) = 0)
    (x : Tensor C.leg K) : F.prices (Config.of f) x = F.prices C x := by
  refine Quotient.inductionOn x fun A => ?_
  have ht := F.transport (fun D => (hW D).1) A f C.point
  simp only [hd, h, zero_mul, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at ht
  exact ht

/-- The completed family has the metric of the completion on pairs and
preserves all the weighted logarithms along the canonical map. -/
theorem completion :
    ∃ (V : Config (Completion X) → ℝ) (G : SpectralFamily K mode V), (∀ C, V C ∈ Set.Icc 0 1) ∧
      (∀ a b, V (Config.pair a b) = dist a b) ∧
      ∀ C x, G.prices (C.move ((↑) : X → Completion X)) x = F.prices C x := by
  choose v hv he using approximate (X := X)
  let f := fun (n : ℕ) (y : Completion X) => v y n
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨V, G, hV, hq, hp⟩ := ultralimit U (fun n => W ∘ Config.move (f n))
    (fun n => F.pull (f n)) (fun _ _ => hW _)
  refine ⟨V, G, hV, fun a b => ?_, fun C x => ?_⟩
  · have h := (hv a).dist (hv b)
    simp only [Completion.dist_eq] at h
    have h' := hq (Config.pair a b)
    simp only [Function.comp_apply, Config.move_pair, hd] at h'
    exact tendsto_nhds_unique h' (h.mono_left (Ultrafilter.of_le _))
  let D := C.move ((↑) : X → Completion X)
  refine tendsto_nhds_unique_of_eventuallyEq (hp D x) tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  exact prices_dist_zero F hW hd C (f n ∘ D.point) (fun i => he _ _ rfl n) x

end
end ZilberPink.Spectrum.SpectralFamily
