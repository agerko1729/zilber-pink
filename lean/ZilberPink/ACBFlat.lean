import ZilberPink.ACBDisk
import ZilberPink.ZMTails
import ZilberPink.ZNCurve
import ZilberPink.FMFiber
import ZilberPink.YPTopology

/-!
# Flat markings of holomorphic curves

Reverse transport on the path cover is compatible
with the integral transition in a neighborhood.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set PathCover PuncturedLine
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    {z : X} {x : ℂ} {f : ℂ → X} {A : ℂ → RationalChange r}

def FlatAt (z : X) (f : ℂ → X) (A : ℂ → RationalChange r) (x : ℂ) : Prop :=
  (∃ γ : Path (M.point (f x)) (M.point z), V.transportChange γ = A x) ∧
  ∀ᶠ y in 𝓝 x, ∃ h : f y ∈ V.patch (f x), A y = A x * V.transition h (V.covers (f y))

noncomputable def backChange (q : Total (M.point z)) : RationalChange r :=
  (V.arcChange (Homeomorph.refl M.Points) q.path)⁻¹

theorem backChange_reached (q : Total (M.point z)) :
    ∃ γ : Path q.proj (M.point z), V.transportChange γ = V.backChange q := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective q.path
  let δ := γ.map (Homeomorph.refl M.Points).continuous
  refine ⟨δ.symm, ?_⟩
  rw [backChange,← hγ,arcChange_mk]
  exact V.transportChange_symm δ

theorem backChange_near (q : Total (M.point z)) :
    ∀ᶠ s in 𝓝 q, ∃ h : M.value s.proj ∈ V.patch (M.value q.proj),
      V.backChange s = V.backChange q * V.transition h (V.covers (M.value s.proj)) := by
  let i := M.value q.proj
  filter_upwards [eventually_extension q (V.isOpen_latticePatch i) (V.covers i)] with s hs
  obtain ⟨γ,hγ,he⟩ := hs
  have hg (t) : M.value (γ t) ∈ V.patch i := hγ ⟨t,rfl⟩
  have hy : M.value s.proj ∈ V.patch i := by simpa using hg 1
  refine ⟨hy,?_⟩
  let e := Homeomorph.refl M.Points
  let δ := γ.map e.continuous
  have hh : V.transportChange δ.symm = V.transition hy (V.covers (M.value s.proj)) := by
    rw [V.transportChange_in δ.symm (fun t => hg _) hy (V.covers i)]
    change V.transition (V.covers i) (V.covers i) * _ = _
    rw [transition_self,one_mul]
    rfl
  unfold backChange
  rw [← he,arcChange_trans,arcChange_mk,mul_inv_rev,← transportChange_symm]
  exact congrArg _ hh

theorem flatAt_of_lift {L : ℂ → Total (M.point z)} (hL : ContinuousAt L x)
    (he : ∀ᶠ y in 𝓝 x, (L y).proj = M.point (f y) ∧ V.backChange (L y) = A y) :
    V.FlatAt z f A x := by
  obtain ⟨hx,hx'⟩ := he.self_of_nhds
  constructor
  · rw [← hx,← hx']
    exact V.backChange_reached (L x)
  filter_upwards [hL.eventually (V.backChange_near (L x)),he] with y hy h
  simpa only [h.1,h.2,hx,hx',M.value_point] using hy

noncomputable def flatFrame (f : ℂ → X) (A : ℂ → RationalChange r) (x : ℂ) := (A x).l * V.H (f x) (f x)

theorem horizontalAt_of_flatAt (h : V.FlatAt z f A x) (hf : M.HolomorphicCurveAt f x) :
    HorizontalAt V.weight V.label (V.Q z) (V.flatFrame f A) x := by
  obtain ⟨⟨γ,hγ⟩,ht⟩ := h
  refine ⟨?_,?_⟩
  · rw [flatFrame,← hγ]
    exact V.polarized_in_marking γ (V.covers (f x))
  obtain ⟨F,hF⟩ := V.transversality (f x) 1 (f ∘ center x) hf.plot
    ((tendsto_center x).eventually (ht.mono fun _ hh => hh.choose))
  refine ⟨_,hF.of_change (A x).l (A x).det_left_ne_zero ?_⟩
  filter_upwards [(tendsto_center x).eventually ht] with t hh p
  obtain ⟨hy,he⟩ := hh
  simp only [Function.comp_apply,flatFrame,he,RationalChange.mul_l,mul_assoc]
  rw [← V.transition_step hy (V.covers _) p]
  unfold step
  rw [columnSpace_mul,columnSpace_mul]

end ZilberPink.Coordinates.Variation
