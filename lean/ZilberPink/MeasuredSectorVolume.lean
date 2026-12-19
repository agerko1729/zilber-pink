import ZilberPink.MeasuredGenericVolume
import ZilberPink.ABRSector

/-!
# From bounded-depth sector measurements to generic volume

A single degree and order are tested. The marked
height of the generic point need not be estimated
before choosing the band.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {A : Set X}

open Jets Tensor
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X}

def HasSectorVolumeBand (V : Variation M r) (I : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X) : Prop :=
  let l := equationDegree V.weight V.label
  ∃ (x : X) (K : Type) (_ : TopologicalSpace K) (_ : CompactSpace K) (j : ℕ)
    (S : HolomorphicSector M x K j) (C : ℝ) (c m : ℕ) (k : ℕ → ℝ),
    (Jets.radius V.label:ℝ) ≤ C ∧ Tendsto k (I : Filter ℕ) atTop ∧
    ∀ᶠ a in (I : Filter ℕ), k a ≤ (u a:ℝ)^c ∧
      ∃ (s : V.GenericMark x (Z a)) (p : K) (v : Vec j) (y : X) (γ : Path (M.point y) (M.point x))
        (B : PolynomialBasis s.group l) (e : PolynomialGauge s.group l) (t : ℕ) (φ : Vec t → Mat r) (η : ℝ),
        S.lift (p,v) = ⟨M.point y,.mk γ.symm⟩ ∧ (∀ i, 1 ≤ (v i).im) ∧ 1+‖v‖ ≤ (k a)^m ∧
        0 ≤ η ∧ Submodule.span ℤ (Set.range B) = integralPolynomials s.group l ∧
        QuotientGauge V.weight V.label (V.Q x) (V.transportedFrame γ).val e ∧
        HasMeasuredBands s.group V.label (V.transportedFrame γ).val φ l 1 B e (k a) C η

theorem HasSectorVolumeBand.genericVolume (h : V.HasSectorVolumeBand I u Z) (hs : M.Smooth) :
    V.HasGenericVolume I u Z := by
  obtain ⟨x,K,tK,cK,j,S,C,c,m,k,hC,hk,h⟩ := h
  letI := tK
  letI := cK
  let l := equationDegree V.weight V.label
  obtain ⟨L,D,_,hD⟩ := V.sector_gauge hs S m
  let E := max (D:ℝ) C
  have hE : 0 ≤ E := (Nat.cast_nonneg _).trans (le_max_left _ _)
  refine ⟨x,E*l,c,by positivity,?_⟩
  filter_upwards [h,hk.eventually (eventually_gt_atTop (max 1 (L:ℝ)))] with a h hk
  obtain ⟨hku,s,p,v,y,γ,B,e,t,φ,η,hv,hi,hdepth,hη,hB,he,hm⟩ := h
  have hk' := (le_max_left _ _).trans_lt hk
  have hL := (le_max_right _ _).trans hk.le
  have hg := hD _ hL p v hi hdepth y γ hv s.group s.rational.one_mem l e he
  refine ⟨s,k a,hk',hku,B,e,hB,?_,?_⟩
  · apply (hg.mono ?_).1
    exact Real.rpow_le_rpow_of_exponent_le hk'.le (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  apply le_trans _ (hm.volume_ge (V.transportedFrame γ).property hk' hη hC)
  rw [← mul_assoc 3 E]
  apply neg_le_neg
  gcongr
  exact le_max_right _ _

end ZilberPink.Coordinates.Variation
