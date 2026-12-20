import ZilberPink.HiggsGermLocal
import ZilberPink.GaugeCorrectionPaths
import ZilberPink.ABATorus
import ZilberPink.ENWeightZero

/-!
# Global flatness of graded sections of subpower growth

For a weight-zero system with full algebraic monodromy
Lie algebra, every such section in a nonzero degree
vanishes.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Set Matrix Filter SplitAnalytic FixedPart FiniteMonodromy PuncturedLine AffineLine PlaneVariation
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {p : ℤ} {V : Variation (model P) r} {f : Space P → Vec r}

private theorem near_coord {x : Space P} {Q : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (coord x), Q z) :
    (model P).Near x (fun y => Q (coord y)) := by
  refine ⟨0,by simp,{v | Q (v 1)},?_,fun _ _ ht => by simpa using ht⟩
  rw [chart_zero]
  have ha : Continuous (fun v : Vec 2 => v 1) := continuous_apply _
  exact (ha.continuousAt (x := ![1,coord x])).eventually h

theorem Field.flat (h : Field V p f) (hs : Subpower P (size V p f)) (x : Space P) :
    (model P).Near x (fun y => (V.patchMatrix x y).mulVec (f y) = f x) := by
  obtain ⟨v,S,he,hv⟩ := h.represent x
  have hm : IsLocalMax (value V.weight V.label (V.Q x) (V.H x ∘ line P) p v) (coord x) := by
    filter_upwards [hv,P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem x)] with z hz hn
    rw [← hz,← hv.self_of_nhds,h.logMaximum.constant hs hn (coord_notMem x)]
  have hk : ∀ᶠ z in 𝓝 (coord x), (V.patchMatrix x (line P z)).mulVec (f (line P z)) = f x := by
    filter_upwards [he,S.flat hm] with z hz hu
    rw [Function.comp_apply,Function.comp_apply,hz,he.self_of_nhds,line_coord,Variation.patchMatrix_self,one_mulVec] at hu
    exact hu
  simpa only [line_coord] using near_coord hk

theorem Field.transport (h : Field V p f) (hs : Subpower P (size V p f))
    {x y : Space P} (γ : Path ((model P).point x) ((model P).point y)) :
    (V.transportChange γ).l.mulVec (f x) = f y := by
  have he : V.FlatOperation (fun x _ _ => f x) := Variation.flatOperation_of_local
    (fun x => (h.flat hs x).mono fun _ hy _ _ _ => hy)
  exact he _ _ γ 0 0

theorem Field.algebraic_fixed (h : Field V p f) (hs : Subpower P (size V p f))
    {x : Space P} {A : Mat r} (hA : A ∈ V.algebraicMonodromy x) : A.mulVec (f x) = f x := by
  funext i
  have hr : FrameRegular (fun T : Mat r => T.mulVec (f x) i) :=
    FrameRegular.sum Finset.univ fun j => (FrameRegular.entry i j).mul (FrameRegular.const (f x j))
  have he : A.mulVec (f x) i + (-f x i) = 0 := by
    apply (hr.add (FrameRegular.const (-f x i))).zero_of_mem_closure
      (by rintro _ ⟨e,_,rfl⟩; exact e.det_left_ne_zero) _ hA
    rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
    rw [h.transport hs γ,add_neg_cancel]
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using he)

theorem Field.vanish (h : Field V p f) (hs : Subpower P (size V p f)) (hw : V.weight = 0)
    {z : Space P} (hV : V.FullMonodromyLie (smooth P) z) (hp : p ≠ 0) : f = 0 := by
  funext x
  have hd := (V.polarized x x (V.covers x)).basis
  by_contra hn
  apply hp
  apply torus_character_injective
  intro t ht
  have hA := hV.torus_le_at x (torusOperator_mem _ _ _ hd ht)
  rw [hw] at hA
  have he := (weightZero_piece_iff hd p (f x)).mp (h.pure x) t ht
  rw [h.algebraic_fixed hs hA] at he
  apply smul_left_injective ℂ (show f x ≠ 0 from hn)
  simpa using he.symm

end
end ZilberPink.Coordinates.HiggsGerm
