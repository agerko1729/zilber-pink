import ZilberPink.PeriodFactorCollisions
import ZilberPink.ChartCover

/-!
# Common coordinates for a dominant finite-fiber correspondence

Choose good coordinates downstairs. Upstairs they can be read
as single Segre coordinates. The only further collisions to
exclude are pairs above the same point.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Segre

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m d : ℕ}
    (M : ProjectiveModel X n) (N : ProjectiveModel T m)

theorem segre_project_left (i : Fin n) (j : Fin m) (q : Fin d → Fin n) (x : M.Product N)
    (hx : (M.segre N).rep x (index i j) ≠ 0) :
    (M.segre N).project (index i j) (fun k => index (q k) j) x = M.project i q x.fst :=
  congrArg (fun u => u ∘ q) (M.segre_chart_col N ((M.segre_nonzero_iff N).mp hx).2)

variable [IrreducibleSpace X] [IrreducibleSpace T] (Y : Subvariety (M.Product N))

omit [IrreducibleSpace T] in
theorem coordinateTest_of_no_collision {i : Fin n} {j : Fin m} {q : Fin d → Fin n} {x : M.Product N}
    (ho : x.fst ∈ M.coordinateTest (whole X) i q) (hj : N.rep x.snd j ≠ 0)
    (hn : Product.mk x x ∉ closure ((M.segre N).fiberCollisions Y Product.fst)) :
    x ∈ (M.segre N).coordinateTest Y (index i j) (fun k => index (q k) j) := by
  let K := M.segre N
  let f : K.Product K → M.Product M := fun u => ⟨u.fst.fst,u.snd.fst⟩
  have hf : Continuous f := (((M.regular_fst N).comp (K.regular_fst K)).segreMk
    ((M.regular_fst N).comp (K.regular_snd K))).continuous
  let E := closure (K.fiberCollisions Y Product.fst) ∪ f ⁻¹' closure (M.collisions (whole X) i q)
  have hc : IsClosed E := isClosed_closure.union (isClosed_closure.preimage hf)
  have hs : K.collisions Y (index i j) (fun k => index (q k) j) ⊆ E := by
    rintro u ⟨hx,hy,hu,hv,he,hd⟩
    by_cases h : u.fst.fst = u.snd.fst
    · exact Or.inl (subset_closure ⟨hx,hy,h,hd⟩)
    exact Or.inr (subset_closure ⟨mem_univ _,mem_univ _,((M.segre_nonzero_iff N).mp hu).1,
      ((M.segre_nonzero_iff N).mp hv).1,
      (M.segre_project_left N i j q _ hu).symm.trans (he.trans (M.segre_project_left N i j q _ hv)),h⟩)
  exact ⟨(M.segre_nonzero_iff N).mpr ⟨ho.1,hj⟩,fun h => (closure_minimal hs hc h).elim hn ho.2⟩

theorem exists_common_coordinates (hp : (M.regular_fst N).imageClosure Y = whole X)
    (h : ∀ x, ((Y : Set (M.Product N)) ∩ Product.fst ⁻¹' {x}).Finite) :
    ∃ (i : Fin n) (j : Fin m) (q : Fin (Order.height (whole X)).toNat → Fin n) (x : M.Product N),
      x ∈ (Y : Set (M.Product N)) ∧ x.fst ∈ M.coordinateTest (whole X) i q ∧
      x ∈ (M.segre N).coordinateTest Y (index i j) (fun k => index (q k) j) := by
  let K := M.segre N
  obtain ⟨a,⟨i,q,ha⟩,_⟩ := M.exists_goodCoordinates (whole X)
  have hm : a ∈ closure (Product.fst '' (Y : Set (M.Product N))) := by
    change a ∈ ((M.regular_fst N).imageClosure Y : Set X)
    rw [hp]
    exact mem_univ _
  have ho := M.isOpen_coordinateTest (whole X) i q
  obtain ⟨_,hu,x,hx,rfl⟩ := mem_closure_iff.mp hm _ ho ha
  obtain ⟨y,hy,he⟩ := (M.regular_fst N).exists_outside_fiberCollisions Y h
  let F := closure (K.fiberCollisions Y Product.fst)
  have hf : IsOpen ((fun u => (Product.mk u u : K.Product K)) ⁻¹' Fᶜ) :=
    isClosed_closure.isOpen_compl.preimage (K.regular_id.segreMk K.regular_id).continuous
  obtain ⟨z,hz,h₁,h₂⟩ := Y.isIrreducible.2 _ _ (ho.preimage (M.regular_fst N).continuous) hf
    ⟨x,hx,hu⟩ ⟨y,hy,he⟩
  obtain ⟨j,hj⟩ := exists_nonzero (N.nonzero z.snd)
  exact ⟨i,j,q,z,hz,h₁,M.coordinateTest_of_no_collision N Y h₁ hj h₂⟩

end ZilberPink.Coordinates.ProjectiveModel
