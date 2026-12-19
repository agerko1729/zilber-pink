import ZilberPink.PeriodRationalImageTest

/-!
# A relatively open subset in an algebraic image

A finite family of basic tests suffices on the standard
charts. One basic piece is dense in the irreducible closure.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set AffineTest MvPolynomial

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
  {M : ProjectiveModel X n} {N : ProjectiveModel T m}

private theorem open_in_test {A : Set X} {S : Set (Vec n)} (hA : IsIrreducible (closure A))
    (hS : Test S) (he : ∀ x j, M.rep x j ≠ 0 → (M.chart j x ∈ S ↔ x ∈ A)) :
    ∃ U : Set X, IsOpen U ∧ (closure A ∩ U).Nonempty ∧ closure A ∩ U ⊆ A := by
  classical
  obtain ⟨F,hF⟩ := hS.basic
  let H := fun j (p : Poly (Fin n)) => {x | M.rep x j ≠ 0 → eval (M.chart j x) p = 0}
  have hH (j) (p) : IsClosed (H j p) := M.isClosed_chart_equation j p
  let K := Fin n × ↥F
  let B := fun i : K => ⋂ a,H i.1 (i.2.val.g a)
  let U := fun i : K => (H i.1 i.2.val.f)ᶜ
  have hc (i) : IsClosed (B i) := isClosed_iInter fun _ => hH _ _
  have hsub : A ⊆ ⋃ i : K, closure (B i ∩ U i) := by
    intro x hx
    obtain ⟨j,hj⟩ := Segre.exists_nonzero (M.nonzero x)
    obtain ⟨t,ht,hg,hf⟩ := (hF _).mp ((he x j hj).mpr hx)
    exact mem_iUnion.mpr ⟨(j,⟨t,ht⟩),subset_closure ⟨mem_iInter.mpr fun a _ => hg a,fun h => hf (h hj)⟩⟩
  have ht := closure_minimal hsub (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  obtain ⟨i,hi⟩ := Cover.one_member hA (fun i : K => closure (B i ∩ U i)) (fun _ => isClosed_closure)
    (fun _ hx => mem_iUnion.mp (ht hx))
  have hpiece : B i ∩ U i ⊆ A := by
    intro x hx
    have hj : M.rep x i.1 ≠ 0 := fun h => hx.2 (fun hn => (hn h).elim)
    exact (he _ _ hj).mp ((hF _).mpr ⟨_,i.2.property,fun a => mem_iInter.mp hx.1 a hj,
      fun h => hx.2 (fun _ => h)⟩)
  have hn : (B i ∩ U i).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,closure_empty] at hi
    exact hA.1.ne_empty (subset_empty_iff.mp hi)
  refine ⟨U i,(hH _ _).isOpen_compl,hn.mono (fun x hx => ⟨subset_closure (hpiece hx),hx.2⟩),?_⟩
  exact fun y hy => hpiece ⟨closure_minimal inter_subset_left (hc i) (hi hy.1),hy.2⟩

/-- A closed correspondence may be reducible. Irreducibility of
the image closure alone suffices for this consequence of Chevalley. -/
theorem exists_open_in_snd_image {R : Set (M.Product N)} (hr : IsClosed R)
    (h : IsIrreducible (closure (Product.snd '' R))) :
    ∃ U : Set T, IsOpen U ∧ (closure (Product.snd '' R) ∩ U).Nonempty ∧
      closure (Product.snd '' R) ∩ U ⊆ Product.snd '' R := by
  obtain ⟨S,hS,he⟩ := M.test_snd_image N hr
  exact open_in_test (M := N) h hS he

theorem RegularInCharts.exists_open_in_image {f : X → T} (hf : M.RegularInCharts N f) (Y : Subvariety X) :
    ∃ U : Set T, IsOpen U ∧ ((hf.imageClosure Y : Set T) ∩ U).Nonempty ∧
      (hf.imageClosure Y : Set T) ∩ U ⊆ f '' (Y : Set X) := by
  let g := fun x => (Product.mk x (f x) : M.Product N)
  have hg : IsClosed (g '' (Y : Set X)) := hf.isClosedEmbedding_graph.isClosedMap _ Y.isClosed
  obtain ⟨S,hS,he⟩ := M.test_snd_image N hg
  rw [image_image] at he
  exact open_in_test (M := N) (hf.imageClosure Y).isIrreducible hS he

end ZilberPink.Coordinates.ProjectiveModel
