import ZilberPink.AffineLoopPieces
import ZilberPink.ProjectivePaths
import ZilberPink.AffineDensity

/-!
# A connected part of a constructible set with large projection
-/

namespace ZilberPink.AffineTest

open Set Function Coordinates Filter
open scoped Topology
noncomputable section

variable {I : Type} [Finite I] {S T : Set (I → ℂ)}

theorem Test.connected_pieces (hS : Test S) :
    ∃ (ι : Type) (_ : Finite ι) (A : ι → Set (I → ℂ)),
      (∀ i, Test (A i) ∧ IsPathConnected (A i)) ∧ S = ⋃ i, A i := by
  letI := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let r : Vec (Fintype.card I) → (I → ℂ) := fun x => x ∘ e
  have h : Test (r ⁻¹' S) := hS.preimage fun i => Expression.proj (e i)
  obtain ⟨ι,hι,B,f,_,hc,ht,he⟩ := h.smooth_pieces
  have hr : Continuous r := continuous_pi fun i => continuous_apply (e i)
  refine ⟨ι,hι,fun i => r '' range (f i),fun i => ⟨(ht i).project e,?_⟩,?_⟩
  · letI := (B i).M.pathConnected_points
    have hp := isPathConnected_range (hc i)
    have hh : range (f i ∘ (B i).M.value) = range (f i) := rfl
    rw [hh] at hp
    exact hp.image' hr.continuousOn
  have hs : Surjective r := fun y => ⟨y ∘ e.symm,funext fun i => congrArg y (e.symm_apply_apply i)⟩
  rw [← image_iUnion,← he,hs.image_preimage]

theorem Test.exists_connected {Y : Type} [TopologicalSpace Y] (hS : Test S) (hT : T ⊆ S)
    (f : (I → ℂ) → Y) (hn : ¬ IsMeagre (f '' T)) :
    ∃ A ⊆ S, Test A ∧ IsPathConnected A ∧ ¬ IsMeagre (f '' A) ∧ (A ∩ T).Nonempty := by
  obtain ⟨ι,hι,B,hb,he⟩ := hS.connected_pieces
  letI := hι
  obtain ⟨i,hi⟩ : ∃ i, ¬ IsMeagre (f '' (B i ∩ T)) := by
    by_contra! h
    apply hn
    apply (isMeagre_iUnion h).mono
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (he ▸ hT hx)
    exact mem_iUnion.mpr ⟨i,x,⟨hi,hx⟩,rfl⟩
  refine ⟨B i,he.symm ▸ subset_iUnion B i,(hb i).1,(hb i).2,fun h => hi (h.mono (image_mono inter_subset_left)),?_⟩
  by_contra! h
  exact hi (by rw [h,image_empty]; exact IsMeagre.empty)

theorem Test.interior_nonempty {n : ℕ} {U : Set (Vec n)} (h : Test U)
    (hn : ¬ IsMeagre U) : (interior U).Nonempty := by
  obtain ⟨F,hF⟩ := h.basic
  let T := fun c : F => {x : Vec n | (∀ i, MvPolynomial.eval x (c.val.g i) = 0) ∧ MvPolynomial.eval x c.val.f ≠ 0}
  have he : U = ⋃ c, T c := by
    ext x
    rw [hF,mem_iUnion]
    exact ⟨by rintro ⟨c,hc,hh⟩; exact ⟨⟨c,hc⟩,hh⟩,by rintro ⟨c,hc⟩; exact ⟨_,c.property,hc⟩⟩
  obtain ⟨c,hc⟩ : ∃ c, ¬ IsMeagre (T c) := by
    by_contra! h'
    exact hn (he.symm ▸ isMeagre_iUnion h')
  have hg (i) : c.val.g i = 0 := by
    by_contra hh
    let Z := {x : Vec n | MvPolynomial.eval x (c.val.g i) = 0}
    have hz : IsClosed Z := isClosed_eq (c.val.g i).continuous_eval continuous_const
    have hm : IsNowhereDense Z := by
      change interior (closure Z) = ∅
      rw [hz.closure_eq]
      refine not_nonempty_iff_eq_empty.mp ?_
      rintro ⟨x,hx⟩
      obtain ⟨y,hy,hy'⟩ := ((PrimeChart.frequently_eval_ne hh x).and_eventually (mem_interior_iff_mem_nhds.mp hx)).exists
      exact hy hy'
    exact hc (hm.isMeagre.mono fun _ hx => hx.1 i)
  have ho : IsOpen (T c) := by
    have hh : T c = {x | MvPolynomial.eval x c.val.f ≠ 0} := by ext; simp [T,hg]
    rw [hh]
    exact isOpen_ne_fun c.val.f.continuous_eval continuous_const
  have hne : (T c).Nonempty := by
    by_contra! h'
    exact hc (h'.symm ▸ IsMeagre.empty)
  exact hne.mono (interior_maximal (he.symm ▸ subset_iUnion T c) ho)

end
end ZilberPink.AffineTest
