import ZilberPink.ADCDisk

/-!
# Meromorphic disks and regular maps

Every Zariski closed membership condition stabilizes at
a meromorphic puncture. A finite Zariski open cover thus
has a member containing the entire germ.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter MvPolynomial
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
  {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {g : ℂ → X} {p : ℂ} {S : Set X}

theorem MeromorphicCurveAt.eval_chart (h : M.MeromorphicCurveAt g p) (j : Fin n)
    (q : MvPolynomial (Fin n) ℂ) : MeromorphicAt (fun z => eval (M.chart j (g z)) q) p := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using MeromorphicAt.const c p
  | add a b ha hb => simpa only [map_add] using ha.fun_add hb
  | mul_X q i hq => simpa only [map_mul,eval_X] using hq.fun_mul (h.chart j i)

theorem MeromorphicCurveAt.eventually_mem (h : M.MeromorphicCurveAt g p) (hs : IsClosed S)
    (hf : ∃ᶠ z in 𝓝[≠] p, g z ∈ S) : ∀ᶠ z in 𝓝[≠] p, g z ∈ S := by
  have h' := h
  obtain ⟨j,hj,_⟩ := h'
  obtain ⟨C,hC,he⟩ := (M.closed_iff S).mp hs
  obtain ⟨E,hE⟩ := hC.1
  obtain ⟨F,hF⟩ : (Ideal.span E).FG := IsNoetherian.noetherian _
  have hw : ∀ᶠ z in 𝓝[≠] p, g z ∈ S ↔ ∀ q ∈ F, eval (M.chart j (g z)) q = 0 := by
    filter_upwards [hj] with z hz
    rw [he,mem_preimage,M.cone_chart hz hC,hE]
    let K := RingHom.ker (eval (M.chart j (g z)))
    change E ⊆ K ↔ (F : Set (MvPolynomial (Fin n) ℂ)) ⊆ K
    rw [← Ideal.span_le,← Ideal.span_le,hF]
  have hh q (hq : q ∈ F) : ∀ᶠ z in 𝓝[≠] p, eval (M.chart j (g z)) q = 0 := by
    rcases (h.eval_chart j q).eventually_eq_zero_or_eventually_ne_zero with h₁ | h₂
    · exact h₁
    obtain ⟨z,hz,h₃,h₄⟩ := (hf.and_eventually (hw.and h₂)).exists
    exact (h₄ (h₃.mp hz q hq)).elim
  filter_upwards [hw,(eventually_all_finset F).mpr hh] with z hz he
  exact hz.mpr he

theorem meromorphicDiskTest_of_isClosed (M : ProjectiveModel X n) (h : IsClosed S) :
    M.MeromorphicDiskTest S :=
  fun _ _ hm => hm.eventually_mem h

theorem MeromorphicCurveAt.eventually_in_cover {ι : Type} (h : M.MeromorphicCurveAt g p)
    (U : ι → Set X) (ho : ∀ i, IsOpen (U i)) (hc : univ ⊆ ⋃ i, U i) :
    ∃ i, ∀ᶠ z in 𝓝[≠] p, g z ∈ U i := by
  letI := M.noetherian
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U ho hc
  by_contra! hn
  have ht i : ∀ᶠ z in 𝓝[≠] p, g z ∉ U i := h.eventually_mem (ho i).isClosed_compl (hn i)
  obtain ⟨z,hz⟩ := ((eventually_all_finset F).mpr fun i _ => ht i).exists
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hF (mem_univ (g z)))
  exact hz i hi hu

theorem RegularInCharts.meromorphicCurveAt {f : X → Y} (hf : M.RegularInCharts N f)
    (h : M.MeromorphicCurveAt g p) : N.MeromorphicCurveAt (f ∘ g) p := by
  choose U i j P D ho hx he using hf
  obtain ⟨x,hx'⟩ := h.eventually_in_cover U ho (fun y _ => mem_iUnion.mpr ⟨y,hx y⟩)
  refine ⟨j x,hx'.mono (fun z hz => (he x (g z) hz).2.1),fun k => ?_⟩
  apply ((h.eval_chart (i x) (P x k)).div (h.eval_chart (i x) (D x k))).congr
  filter_upwards [hx'] with z hz
  exact ((he x (g z) hz).2.2 k).2.symm

theorem MeromorphicDiskTest.preimage {f : Y → X} (h : M.MeromorphicDiskTest S)
    (hf : N.RegularInCharts M f) : N.MeromorphicDiskTest (f ⁻¹' S) :=
  fun g hg hm => h (f ∘ g) (fun t ht => hf.holomorphicCurveAt (hg t ht)) (hf.meromorphicCurveAt hm)

end ZilberPink.Coordinates.ProjectiveModel
