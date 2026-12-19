import ZilberPink.MultisectionMinimal
import ZilberPink.AffineLine

/-!
# Generic finiteness of a minimal dominant map

No affine coordinate on a minimal source can yield
a dominant map to the target times an affine line.
Such a map would have a full open set in its image
and a proper coordinate fiber would still dominate.
-/

namespace ZilberPink.Coordinates.Multisection

open Function Set ProjectiveModel
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

private abbrev line : ModelObj := ⟨AffineLine.Space ∅,2,AffineLine.model ∅,AffineLine.smooth ∅⟩

include hf in
private theorem nondominant {g : A.X → line.X} (hg : A.M.RegularInCharts line.M g)
    (hm : ∀ S : Set A.X, IsClosed S → Dense (f '' S) → S = univ) :
    ¬ DenseRange (fun x => (Product.mk (f x) (g x) : (B.product line).X)) := by
  intro hd
  let F := fun x => (Product.mk (f x) (g x) : (B.product line).X)
  have hF := hf.segreMk hg
  have he : (hF.imageClosure (whole A.X) : Set (B.M.Product line.M)) = univ := by
    change closure (F '' univ) = univ
    rw [image_univ,hd.closure_range]
  obtain ⟨U,ho,⟨u,_,hu⟩,hsub⟩ := hF.exists_open_in_image (whole A.X)
  let S := g ⁻¹' {u.snd}
  let W := (fun t => (Product.mk t u.snd : (B.product line).X)) ⁻¹' U
  have hw : Dense W := ModelObj.dense_open (ho.preimage (B.M.regular_mk_right line.M u.snd).continuous)
    ⟨u.fst,hu⟩
  have hs : Dense (f '' S) := by
    apply hw.mono
    intro t ht
    obtain ⟨a,_,ha⟩ := hsub ⟨he.symm ▸ mem_univ (Product.mk t u.snd),ht⟩
    exact ⟨a,congrArg Product.snd ha,congrArg Product.fst ha⟩
  letI := line.M.t1
  have hS := hm S (isClosed_singleton.preimage hg.continuous) hs
  have hu' (v : line.X) : v = u.snd := by
    have hcl : IsClosed (Product.snd ⁻¹' {u.snd} : Set (B.product line).X) :=
      isClosed_singleton.preimage (B.M.regular_snd line.M).continuous
    apply closure_minimal _ hcl (hd (Product.mk u.fst v))
    rintro _ ⟨x,rfl⟩
    exact show x ∈ S from hS.symm ▸ mem_univ x
  have hx := (hu' (AffineLine.of 0 (by simp))).trans (hu' (AffineLine.of 1 (by simp))).symm
  exact zero_ne_one (congrArg AffineLine.coord hx)

include hf in
private theorem finite_coordinate (j i : Fin A.n) (hj : ∀ x, A.M.rep x j ≠ 0)
    (hm : ∀ S : Set A.X, IsClosed S → Dense (f '' S) → S = univ) :
    ∃ U : Set B.X, IsOpen U ∧ U.Nonempty ∧
      ∀ t ∈ U, ((fun x => A.M.chart j x i) '' (f ⁻¹' {t})).Finite := by
  let g : A.X → line.X := fun x => AffineLine.of (A.M.chart j x i) (by simp)
  have hg : A.M.RegularInCharts line.M g := by
    intro x
    refine ⟨univ,j,0,![1,MvPolynomial.X i],fun _ => 1,isOpen_univ,mem_univ _,fun y _ => ?_⟩
    refine ⟨hj y,by simp [line],fun k => ?_⟩
    fin_cases k <;> simp [line,g]
  let F := fun x => (Product.mk (f x) (g x) : (B.product line).X)
  let Y := closure (range F)
  obtain ⟨u,hu⟩ := not_forall.mp (show ¬ ∀ t, t ∈ Y from nondominant hf hg hm)
  let U := (fun t => (Product.mk t u.snd : (B.product line).X)) ⁻¹' Yᶜ
  refine ⟨U,isClosed_closure.isOpen_compl.preimage (B.M.regular_mk_right line.M u.snd).continuous,
    ⟨u.fst,hu⟩,fun t ht => ?_⟩
  let Z := (fun v => (Product.mk t v : (B.product line).X)) ⁻¹' Y
  have hz : IsClosed Z := isClosed_closure.preimage (B.M.regular_mk_left line.M t).continuous
  have hne : Z ≠ univ := fun h => ht (show u.snd ∈ Z from h.symm ▸ mem_univ _)
  have hfin : Z.Finite := (CofiniteTopology.isClosed_iff.mp hz).resolve_left hne
  refine (hfin.image AffineLine.coord).subset ?_
  rintro _ ⟨x,rfl,rfl⟩
  exact ⟨g x,subset_closure (mem_range_self _),rfl⟩

include hf in
theorem generic_finite (j : Fin A.n) (hj : ∀ x, A.M.rep x j ≠ 0)
    (hm : ∀ S : Set A.X, IsClosed S → Dense (f '' S) → S = univ) :
    ∃ U : Set B.X, IsOpen U ∧ U.Nonempty ∧ ∀ t ∈ U, (f ⁻¹' {t}).Finite := by
  choose U ho hn ht using fun i => finite_coordinate hf j i hj hm
  have hne : (⋂ i,U i).Nonempty := by
    by_contra h
    have hh : ∀ t ∈ (whole B.X : Set B.X), ∃ i, t ∈ (U i)ᶜ := by
      intro t _
      exact not_forall.mp fun h' => h ⟨t,mem_iInter.mpr h'⟩
    obtain ⟨i,hi⟩ := Cover.one_member (whole B.X).isIrreducible _ (fun i => (ho i).isClosed_compl) hh
    obtain ⟨t,ht⟩ := hn i
    exact hi (mem_univ t) ht
  refine ⟨_,isOpen_iInter_of_finite ho,hne,fun t h => ?_⟩
  let W := fun i => (fun x => A.M.chart j x i) '' (f ⁻¹' {t})
  have hw : (univ.pi W).Finite := Set.Finite.pi fun i => ht i t (mem_iInter.mp h i)
  have hi : Injective (A.M.chart j) := fun u v => A.M.eq_of_chart_eq (hj u) (hj v)
  exact (hw.preimage hi.injOn).subset fun x hx i _ => mem_image_of_mem _ hx

end
end ZilberPink.Coordinates.Multisection
