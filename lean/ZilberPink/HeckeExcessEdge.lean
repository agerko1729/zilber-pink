import ZilberPink.HeckeExcessMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# A boundary point at which just one period exits the upper half-plane
-/

namespace ZilberPink.Legendre.HeckeExcess

open Filter Function Set Coordinates
open scoped Topology
noncomputable section

theorem boundary_infinite {C : Set ℂ} (ho : IsOpen C) (hn : C.Nonempty) (hp : (closure C)ᶜ.Nonempty) :
    (closure C \ C).Infinite := by
  intro hf
  have hc := (hf.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex];norm_num)).isConnected.isPreconnected
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := hp
  obtain ⟨z,_,hz,hz'⟩ := hc C (closure C)ᶜ ho isClosed_closure.isOpen_compl
    (fun z hz => by by_cases h : z ∈ C; exact Or.inl h; exact Or.inr (fun hh => hz ⟨hh,h⟩))
    ⟨x,fun h => h.2 hx,hx⟩ ⟨y,fun h => hy h.1,hy⟩
  exact hz' (subset_closure hz)

theorem den_open {T : Mat 2} {x : ℂ} (h : den T x ≠ 0) : ∀ᶠ z in 𝓝 x, den T z ≠ 0 :=
  ((continuousAt_const.mul continuousAt_id).add continuousAt_const).eventually_ne h

def upper (T : Mat 2) : Set ℂ := {z | den T z ≠ 0 ∧ 0 < (run T z).im}

theorem open_upper (T : Mat 2) : IsOpen (upper T) :=
  isOpen_iff_mem_nhds.mpr fun _ h => (den_open h.1).and
    (((Complex.continuous_im.continuousAt.comp (regular h.1).continuousAt).tendsto).eventually (lt_mem_nhds h.2))

theorem boundary_nonneg {T : Mat 2} {z : ℂ} (h : z ∈ closure (upper T)) (hd : den T z ≠ 0) :
    0 ≤ (run T z).im := by
  by_contra! hh
  obtain ⟨u,hu,hv⟩ := ((mem_closure_iff_frequently.mp h).and_eventually
    ((Complex.continuous_im.continuousAt.comp (regular hd).continuousAt).eventually (gt_mem_nhds hh))).exists
  exact (not_lt_of_ge hu.2.le) hv

theorem exterior {T : Mat 2} (hd : T.det ≠ 0) : (closure (upper T))ᶜ.Nonempty := by
  have hf := (poles (inv_det hd)).countable.dense_compl ℂ (-Complex.I)
  obtain ⟨w,hw,he⟩ := ((mem_closure_iff_frequently.mp hf).and_eventually
    ((Complex.continuous_im.tendsto _).eventually (gt_mem_nhds (by simp : (-Complex.I).im < 0)))).exists
  have hm := (run_matches (show den T⁻¹ w ≠ 0 from hw)).inverse
  rw [Matrix.nonsing_inv_nonsing_inv T (isUnit_iff_ne_zero.mpr hd)] at hm
  refine ⟨run T⁻¹ w,fun h => ?_⟩
  have h' := boundary_nonneg h (hm.denom_ne hd)
  rw [run_eq hm hd] at h'
  exact he.not_ge h'

variable {I : Type} (M : I → Mat 2) (s : Finset I)

def region : Set ℂ := {z | ∀ i ∈ s, z ∈ upper (M i)}

theorem open_region : IsOpen (region M s) :=
  isOpen_iff_mem_nhds.mpr fun _ h => (eventually_all_finset s).mpr fun i hi =>
    (open_upper _).mem_nhds (h i hi)

def component (x : ℂ) := connectedComponentIn (region M s) x

theorem exists_edge {x : ℂ} (hx : x ∈ region M s) (hs : s.Nonempty)
    (hd : ∀ i ∈ s, (M i).det ≠ 0) (hr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ RealMap (M j*(M i)⁻¹)) :
    ∃ z ∈ closure (component M s x), ∃ i ∈ s, den (M i) z ≠ 0 ∧ (run (M i) z).im = 0 ∧
      ∀ j ∈ s, j ≠ i → z ∈ upper (M j) := by
  classical
  let C := component M s x
  have hC : C ⊆ region M s := connectedComponentIn_subset _ _
  have hcx : x ∈ C := mem_connectedComponentIn hx
  have hin : (closure C \ C).Infinite := by
    obtain ⟨i,hi⟩ := hs
    obtain ⟨w,hw⟩ := exterior (hd i hi)
    exact boundary_infinite (open_region M s).connectedComponentIn ⟨x,hcx⟩
      ⟨w,fun h => hw (closure_mono (fun _ h => hC h i hi) h)⟩
  let B := ⋃ i ∈ (s : Set I), ⋃ j ∈ ((s.erase i) : Set I),
    {z | den (M i) z ≠ 0 ∧ den (M j) z ≠ 0 ∧ (run (M i) z).im = 0 ∧ (run (M j) z).im = 0}
  have hB : B.Finite := s.finite_toSet.biUnion fun i hi => (s.erase i).finite_toSet.biUnion fun j hj =>
    common_boundary (hd _ hi) (hd _ (Finset.mem_erase.mp hj).2)
      (hr _ hi _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm)
  have hP := s.finite_toSet.biUnion fun i hi => poles (hd _ hi)
  obtain ⟨z,⟨hz,hz'⟩,hn⟩ := not_subset.mp (fun h => hin ((hP.union hB).subset h))
  have hdz (i : I) (hi : i ∈ s) : den (M i) z ≠ 0 :=
    fun he => hn (Or.inl (mem_iUnion₂.mpr ⟨i,hi,he⟩))
  have hu (i : I) (hi : i ∈ s) : 0 ≤ (run (M i) z).im :=
    boundary_nonneg (closure_mono (fun _ h => hC h i hi) hz) (hdz i hi)
  have he : ∃ i ∈ s, (run (M i) z).im = 0 := by
    by_contra! hh
    have hr : z ∈ region M s := fun i hi => ⟨hdz i hi,lt_of_le_of_ne (hu i hi) (hh i hi).symm⟩
    have hp : IsPreconnected C := isPreconnected_connectedComponentIn
    have h := hp.subset_closure (subset_insert z C) (insert_subset hz subset_closure)
    exact hz' (h.subset_connectedComponentIn (mem_insert_of_mem _ hcx) (insert_subset hr hC) (mem_insert _ _))
  obtain ⟨i,hi,he⟩ := he
  refine ⟨z,hz,i,hi,hdz _ hi,he,fun j hj hji => ⟨hdz _ hj,lt_of_le_of_ne (hu j hj) ?_⟩⟩
  exact fun hv => hn (Or.inr (mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr
    ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩,hdz _ hi,hdz _ hj,he,hv.symm⟩⟩))

end
end ZilberPink.Legendre.HeckeExcess
