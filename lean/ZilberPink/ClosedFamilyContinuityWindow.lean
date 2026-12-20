import ZilberPink.ClosedFamilyContinuityLimit

/-! Uniform control on the path cover requires fixing only one closed subset of the punctured plane. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover AffineLine Arithmetic

variable {P : Finset ℂ} (V : Variation (model P) r) (x : punctured P)
    {E : Type*} [TopologicalSpace E] (J : Mat r → E)

abbrev Samples := Sample x V.weight V.label (V.Q (mark x))

def StableReading :=
  ∀ (q : Surface x) (O : Set E), O ∈ 𝓝 (J (V.weilFrame q)) →
    ∃ K : Set ℂ, IsClosed K ∧ K ⊆ punctured P ∧ ∃ W ∈ 𝓝 q,
      ∀ s : Samples V x, s.rep = V.integerPiMatrices (mark x) → s.Fixes K → ∀ p ∈ W, J (s.frame p) ∈ O

variable {V x J}

private def WindowPair (q : Surface x) :=
  {K : Set ℂ // IsClosed K ∧ K ⊆ punctured P} × {W : Set (Surface x) // W ∈ 𝓝 q}

theorem stableReading_of_limit
    (h : ∀ (α : Type) (L : Ultrafilter α) (s : α → Samples V x),
      (∀ i, (s i).rep = V.integerPiMatrices (mark x)) →
      (∀ q, HasDisk coordinate (L:Filter α) V.weight V.label (V.Q (mark x)) (fun i => (s i).frame) q) →
      ∀ q, Tendsto (fun t : α × Surface x => J ((s t.1).frame t.2)) ((L:Filter α) ×ˢ 𝓝 q) (𝓝 (J (V.weilFrame q)))) :
    StableReading V x J := by
  classical
  intro q O hO
  by_contra! hn
  let α := Finset (WindowPair q)
  let K := fun i : α => ⋃ k ∈ i, k.1.val
  let W := fun i : α => ⋂ k ∈ i, k.2.val
  have hf (i : α) : ∃ s : Samples V x, s.rep = V.integerPiMatrices (mark x) ∧ s.Fixes (K i) ∧
      ∃ p ∈ W i, J (s.frame p) ∉ O :=
    hn _ (i.finite_toSet.isClosed_biUnion fun k _ => k.1.property.1) (iUnion₂_subset fun k _ => k.1.property.2)
      _ ((biInter_finset_mem i).mpr fun k _ => k.2.property)
  choose s he hK p hp hbad using hf
  let L := Ultrafilter.of (atTop : Filter α)
  have ha (k : WindowPair q) : ∀ᶠ i in (L : Filter α), k ∈ i :=
    ((eventually_ge_atTop ({k}:α)).mono fun i hi => hi (Finset.mem_singleton_self k)).filter_mono (Ultrafilter.of_le _)
  have hu : Tendsto p (L : Filter α) (𝓝 q) := by
    intro U hU
    let k : WindowPair q := (⟨∅,isClosed_empty,empty_subset _⟩,⟨U,hU⟩)
    exact (ha k).mono fun i hi => mem_iInter₂.mp (hp i) k hi
  have hd (b : Surface x) : HasDisk coordinate (L:Filter α) V.weight V.label (V.Q (mark x)) (fun i => (s i).frame) b := by
    obtain ⟨U,d,ho,hx,hU,he,hd⟩ := exists_disk b
    refine ⟨U,d,ho,hx,he,?_⟩
    let k : WindowPair q := (⟨closure U,isClosed_closure,hU⟩,⟨univ,univ_mem⟩)
    filter_upwards [ha k] with i hi
    have hf : (s i).Fixes U := fun z hz => hK i z (mem_iUnion₂.mpr ⟨k,hi,subset_closure hz⟩)
    exact (s i).horizontal ho (subset_closure.trans hU) hd hf
  obtain ⟨i,hi⟩ := (((h _ L s he hd q).comp (tendsto_id.prodMk hu)).eventually hO).exists
  exact hbad i hi

theorem stable_parts (hV : V.FullMonodromyLie (smooth P) (mark x)) : StableReading V x (parts V.label) := by
  apply stableReading_of_limit
  intro α L s he hd q
  have hu : ∀ᶠ i in (L:Filter α), Equivariant (A:=plane P) (V.Q (mark x)) (V.integerPiMatrices (mark x)) (s i).frame :=
    .of_forall fun i => he i ▸ (s i).equivariant
  exact tendsto_deck (A:=plane P) hV continuous_coordinate (fun _ _ _ => coordinate_plot _ _) hd hu q

end
end ZilberPink.Coordinates.ClosedFamily
