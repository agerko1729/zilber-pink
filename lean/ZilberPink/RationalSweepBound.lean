import ZilberPink.CMSweepConclusion
import ZilberPink.ABZDefined
import ZilberPink.FiniteOpenOptima

/-!
# Transfer of arithmetic drops through a finite projection
-/

namespace ZilberPink.Coordinates.RationalSweep

open Set
noncomputable section
variable {A B : ModelObj} {r s k : ℕ}

/-- Strict arithmetic drops of dimension at most `k` inside `Y` are not dense in it. -/
def Bound (V : Variation A.M r) (Y : Subvariety A.X) (k : ℕ) : Prop :=
  ∃ D : Set A.X, IsClosed D ∧ ¬(Y : Set _) ⊆ D ∧ ∀ Z ≤ Y, sdim Z ≤ (k:ℤ) →
    Chow.DefinedOverAlgebraics A.M.chow (Z : Set _) → V.data.e Z < V.data.e Y → (Z : Set _) ⊆ D

theorem zero_iff (V : Variation A.M r) (Y : Subvariety A.X) : Bound V Y 0 ↔ V.BoundsArithmeticPoints Y := by
  constructor
  · rintro ⟨D,hD,hn,he⟩
    exact ⟨D,hD,hn,fun x hx ha ht => he (point x) (singleton_subset_iff.mpr hx) (A.point_dim x).le ha
      (by rwa [Variation.source_defect_point]) rfl⟩
  rintro ⟨D,hD,hn,he⟩
  refine ⟨D,hD,hn,fun Z hz hk ha ht x hx => ?_⟩
  have hc : point x = Z := by
    by_contra h'
    have hm := sdim_strictMono A.smooth.1 (lt_of_le_of_ne (show point x ≤ Z from singleton_subset_iff.mpr hx) h')
    rw [A.point_dim] at hm
    omega
  rw [← hc] at ha ht
  rw [Variation.source_defect_point] at ht
  exact he x (hz hx) ha ht

theorem bound_iff (V : Variation A.M r) (Y : Subvariety A.X) :
    (∀ k, Bound V Y k) ↔ V.BoundsArithmeticDrops Y := by
  constructor
  · intro h
    obtain ⟨D,hD,hn,he⟩ := h (sdim Y).toNat
    refine ⟨(Y : Set _) ∩ D,Y.isClosed.inter hD,lt_of_le_of_ne inter_subset_left
      (fun hh => hn (hh.ge.trans inter_subset_right)),fun Z hz ha ht x hx => ⟨hz hx,?_⟩⟩
    have hm := (sdim_strictMono A.smooth.1).monotone hz
    exact he Z hz (by omega) ha ht hx
  rintro ⟨D,hD,hn,he⟩ _
  exact ⟨D,hD,hn.not_ge,fun Z hz _ => he Z hz⟩

variable {V : Variation A.M r} {W : Variation A.M s}

theorem Bound.representation {Y : Subvariety A.X} (h : Bound V Y k) (hg : V.LocalHodgeRepresentation W) :
    Bound W Y k := by
  obtain ⟨D,hD,hn,he⟩ := h
  refine ⟨D,hD,hn,fun Z hz hd ha ht => he Z hz hd ha ?_⟩
  have hm := hg.increment A.smooth hz
  simp only [Variation.source_defect_sdim] at ht ⊢
  omega

theorem Bound.pullback {f : B.X → A.X} (h : Bound V (whole A.X) k)
    (hf : B.M.RegularInCharts A.M f) (hs : Function.Surjective f) (hh : ∀ x, (f ⁻¹' {x}).Finite)
    (hb : B.M.StableOverAlgebraics) (ha : A.M.StableOverAlgebraics)
    (he : ∀ σ x, f (hb.act σ x) = ha.act σ (f x)) : Bound (V.pullback hf) (whole B.X) k := by
  obtain ⟨D,hD,hn,hsub⟩ := h
  have heq (Z : Subvariety B.X) : (V.pullback hf).data.e Z = V.data.e (hf.imageClosure Z) := by
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim,
      (V.pullback_ranks hf A.smooth Z).2,hf.sdim_imageClosure_of_finite_fibers hh]
  obtain ⟨x,_,hx⟩ := not_subset.mp hn
  obtain ⟨t,rfl⟩ := hs x
  refine ⟨f ⁻¹' D,hD.preimage hf.continuous,fun hv => hx (hv (mem_univ t)),fun Z _ hd hZ ht y hy => ?_⟩
  rw [heq,heq,hf.imageClosure_whole hs.denseRange] at ht
  exact hsub _ (le_whole _) ((hf.sdim_imageClosure_of_finite_fibers hh Z).trans_le hd)
    (hf.imageClosure_defined hb ha he hZ) ht (subset_closure ⟨y,hy,rfl⟩)

end
end ZilberPink.Coordinates.RationalSweep
