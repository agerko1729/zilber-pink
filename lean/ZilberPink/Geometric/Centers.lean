import ZilberPink.Geometric.Fibers
import ZilberPink.FiniteOpenComponents
import ZilberPink.Isolation.Sections

/-!
# A Hodge-generic center

A dominant family of horizontal germs yields one whose center projects
to a point of full Hodge orbit dimension in any prescribed nonempty
Zariski open set. The proof passes through constant-rank loci before
using a classical neighborhood.
-/

/-!
## Choosing a dominant family of germs

Closedness and density in this file refer to the Zariski topology.
Near a regular point use Baire's theorem for the classical topology.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B C : ModelObj} {f : B.X → C.X}

theorem dense_select {I : Type} [Finite I] {S : I → Set B.X} (h : Dense (⋃ i, S i)) :
    ∃ i, Dense (S i) := by
  classical
  by_contra! hn
  letI := B.M.locallyCompactSpace_points
  let F := range (fun i => closure (S i))
  obtain ⟨x,_,hx⟩ := B.M.exists_avoiding_countable (whole B.X) (S := F) (finite_range _).countable (by
    rintro _ ⟨i,rfl⟩
    exact ⟨isClosed_closure,fun ht => hn i (fun y => ht (mem_univ y))⟩)
  have hc : IsClosed (⋃ i, closure (S i)) := isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (closure_minimal (iUnion_mono (fun i => subset_closure)) hc (h x))
  exact hx ⟨_,⟨i,rfl⟩,hi⟩

theorem dominant_patch {S : Set B.X} (h : Dense (f '' S)) :
    ∃ (Y : Subvariety B.X) (U : Set B.X), Dense (f '' (Y : Set B.X)) ∧ IsOpen U ∧
      ((Y : Set B.X) ∩ U).Nonempty ∧ closure S ∩ U ⊆ (Y : Set B.X) ∧
      (Y : Set B.X) ⊆ closure ((Y : Set B.X) ∩ S) := by
  letI := B.M.noetherian
  let F := maximalMembers (inside (closure S))
  letI := (finite_maximalMembers_inside (show IsClosed (closure S) from isClosed_closure)).to_subtype
  have ht : f '' S ⊆ ⋃ y : F, f '' (y.val : Set B.X) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨Y,hY,hh⟩ := exists_maximal_inside isClosed_closure
      (show point x ∈ inside (closure S) from singleton_subset_iff.mpr (subset_closure hx))
    exact mem_iUnion_of_mem (⟨Y,hY⟩ : F) ⟨x,hh rfl,rfl⟩
  obtain ⟨⟨Y,hY⟩,hd⟩ := dense_select (h.mono ht)
  obtain ⟨U,hu,he,hU⟩ := ProjectiveModel.RegularInCharts.component_patch isClosed_closure hY
  refine ⟨Y,U,hd,hu,he,hU,fun x hx => mem_closure_iff.mpr fun V hv hx' => ?_⟩
  obtain ⟨y,hy,hy'⟩ := Y.isIrreducible.2 U V hu hv he ⟨x,hx,hx'⟩
  obtain ⟨z,hz,hs⟩ := mem_closure_iff.mp (hY.1 hy) _ (hu.inter hv) hy'
  exact ⟨z,hz.2,hU ⟨subset_closure hs,hz.1⟩,hs⟩

theorem generic_near (hf : B.M.RegularInCharts C.M f) (hd : DenseRange f)
    {r : ℕ} (V : Variation C.M r) {p : B.X → Prop} {x : B.X} (hp : B.M.Near x p) :
    ∃ y, p y ∧ V.pointOrbitRank (f y) = V.data.a (whole C.X) := by
  letI := B.M.locallyCompactSpace_points
  let S := RankSections.relative V (whole C.X) \ {whole C.X}
  letI := ((RankSections.countable_relative V (whole C.X)).mono (show S ⊆ _ from diff_subset)).to_subtype
  let F := fun i : S => f ⁻¹' (i.val : Set C.X)
  have hc (i : S) : IsClosed (F i) := i.val.isClosed.preimage hf.continuous
  have hn (i : S) : ¬ (whole B.X : Set B.X) ⊆ F i := by
    intro ht
    have hi : range f ⊆ (i.val : Set C.X) := by rintro _ ⟨y,rfl⟩;exact ht (mem_univ y)
    exact i.property.2 (le_antisymm (show i.val ≤ whole C.X from subset_univ _)
      (fun t _ => closure_minimal hi i.val.isClosed (hd t)))
  let R := fun i : S => B.M.value ⁻¹' (F i)ᶜ
  have ho (i : S) : IsOpen (R i) := (hc i).isOpen_compl.preimage B.M.continuous_value
  have hh (i : S) : Dense (R i) := by
    intro t
    rw [show R i = B.M.value ⁻¹' ((whole B.X : Set B.X) \ F i) by ext; simp [R,whole],B.M.closure_diff (hc i) (hn i)]
    exact mem_univ _
  have h := dense_iInter_of_isOpen ho hh (B.M.point x)
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp h _ ((B.M.eventually_point_iff x (fun t => p (B.M.value t))).mpr hp)
  obtain ⟨Z,hZ,hm,he⟩ := RankSections.exists_relative V
    (show point (f (B.M.value y)) ≤ whole C.X from subset_univ _)
  have hZ' : Z = whole C.X := by
    by_contra hn
    exact (mem_iInter.mp hy' (⟨Z,hZ,hn⟩ : S)) (hm rfl)
  rw [hZ',V.domain_point] at he
  exact ⟨_,hy,he.symm⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Propagating a moving leaf to a Hodge-generic center

Dominance alone does not pass differential conditions to the limit.
Pass to one irreducible component of the closure and the locus of
maximal differential rank before using the analytic family of fibers.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B C : ModelObj} {n r d l s : ℕ} {I : Type} {c : I → ℕ}

theorem twice_near {y : B.X} {b : B.X → Prop} (h : B.M.Near y b) :
    B.M.Near y (fun z => B.M.Near z b) := by
  apply (B.M.eventually_point_iff y (fun v => B.M.Near (B.M.value v) b)).mp
  have hb := (B.M.eventually_point_iff y (fun v => b (B.M.value v))).mpr h
  exact hb.eventually_nhds.mono fun v ht => (B.M.eventually_point_iff (B.M.value v) (fun u => b (B.M.value u))).mp ht

def centers (d : ℕ) (U : B.X → B.X → Mat r) (p : B.X → Vec l)
    (f : B.X → C.X) (T : (∀ i, B.X → Vec (c i)) → B.X → Prop) (S : Set B.X) : Set B.X :=
  {y | ∃ a, B.M.Near y (T a) ∧ ∃ g : Vec d → B.X, g 0 = y ∧
    MovingLeaf (B := B) (C := C) U p f a g ∧ ∀ᶠ t in 𝓝 0, g t ∈ S}

variable {U : B.X → B.X → Mat r} {u : Fin n → B.X → ℂ} {A : B.X → Fin n → Mat r}
  {p : B.X → Vec l} {f : B.X → C.X} {a : ∀ i, B.X → Vec (c i)} {S : Set B.X}
  {Test : (∀ i, B.X → Vec (c i)) → B.X → Prop}

theorem MovingLeaf.in_centers [Finite I] {g : Vec d → B.X}
    (h : MovingLeaf (B := B) (C := C) U p f a g) (hs : Pfaffian B U u A)
    (hf : B.M.RegularInCharts C.M f) (ha : ∀ i, AnalyticAt ℂ (a i ∘ g) 0)
    (hT : B.M.Near (g 0) (Test a)) (hS : ∀ᶠ t in 𝓝 0, g t ∈ S) :
    ∀ᶠ t in 𝓝 0, g t ∈ centers (B := B) (C := C) d U p f Test S := by
  filter_upwards [h.recenter hs hf ha,hS.eventually_nhds,h.plot.eventually_of_near (twice_near hT)] with t ht hS hT
  have hh : Tendsto (fun z : Vec d => t+z) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const_add t).tendsto (0 : Vec d)
  exact ⟨a,hT,_,by rw [add_zero],ht,hh.eventually hS⟩

private theorem max_open (H : B.X → ℕ) (hH : ∀ k, IsClosed {y | H y ≤ k}) (q : ℕ)
    (hb : ∀ y, H y ≤ q) :
    ∃ T : Set B.X, IsOpen T ∧ T.Nonempty ∧ ∀ x ∈ T, ∀ y, H y ≤ H x := by
  have hf : (range H).Finite := (finite_Iic q).subset (by rintro _ ⟨y,rfl⟩;exact hb y)
  obtain ⟨x,_⟩ := (whole B.X).isIrreducible.1
  obtain ⟨k,hk,he⟩ := hf.exists_maximal ⟨H x,mem_range_self _⟩
  have hle (y) : H y ≤ k := le_of_not_gt fun h => h.not_ge (he (mem_range_self y) h.le)
  cases k with
  | zero => exact ⟨univ,isOpen_univ,⟨x,mem_univ _⟩,fun _ _ y => (hle y).trans (Nat.zero_le _)⟩
  | succ k =>
    obtain ⟨z,hz⟩ := hk
    exact ⟨_,(hH k).isOpen_compl,⟨z,by change ¬H z ≤ k;omega⟩,fun _ ht y => (hle y).trans (Nat.succ_le_of_lt (lt_of_not_ge ht))⟩

theorem generic_moving_open [Finite I] (V : Variation C.M s)
    (hF : Pfaffian B U u A) (hp : ScalarVec B p) (hf : B.M.RegularInCharts C.M f)
    (ha : ∀ a {k : ℕ} (b : Vec k → B.X), B.M.Plot b → Test a (b 0) → ∀ i, AnalyticAt ℂ (a i ∘ b) 0)
    (hs : ∀ Y : Subvariety B.X, (Y : Set B.X) ⊆ closure ((Y : Set B.X) ∩ S) →
      ∃ O, IsOpen O ∧ ((Y : Set B.X) ∩ O).Nonempty ∧ (Y : Set B.X) ∩ O ⊆ S)
    {U₀ : Set C.X} (ho₀ : IsOpen U₀) (he₀ : U₀.Nonempty)
    (hd : Dense (f '' centers (B := B) (C := C) d U p f Test S)) :
    ∃ y ∈ centers (B := B) (C := C) d U p f Test S, f y ∈ U₀ ∧ V.pointOrbitRank (f y) = V.data.a (whole C.X) := by
  classical
  let D := centers (B := B) (C := C) d U p f Test S
  obtain ⟨Y,O,hy,ho,ho',hOD,hY⟩ := dominant_patch (B := B) (C := C) hd
  have hDS : D ⊆ S := by rintro _ ⟨_,_,_,rfl,_,h⟩;exact h.self_of_nhds
  obtain ⟨E₀,hE₀,hE₀',hEY⟩ := hs Y (hY.trans (closure_mono (inter_subset_inter_right _ hDS)))
  let E := E₀ ∩ f ⁻¹' U₀
  have he : IsOpen E := hE₀.inter (ho₀.preimage hf.continuous)
  have he' : ((Y : Set B.X) ∩ E).Nonempty := by
    obtain ⟨t,ht⟩ := he₀
    obtain ⟨_,hw,y,hy,rfl⟩ := mem_closure_iff.mp (hy t) _ ho₀ ht
    exact Y.isIrreducible.2 _ _ hE₀ (ho₀.preimage hf.continuous) hE₀' ⟨y,hy,hw⟩
  obtain ⟨P,H,hH,hq⟩ := hF.patch_rank hp Y
  let π := P.piece.val
  have hb (y) : H y ≤ (Order.height Y).toNat := by
    obtain ⟨W,_,hW⟩ := hq y
    have hy := hW.self_of_nhds
    rw [W.center] at hy
    omega
  obtain ⟨T,hT,⟨v,hv⟩,ht⟩ := max_open H hH _ hb
  obtain ⟨N,hN,hNT⟩ := P.piece.embedding.isInducing.isOpen_iff.mp hT
  let R := (O ∩ E) ∩ (P.U ∩ N)
  have hR : IsOpen R := (ho.inter he).inter (P.isOpen.inter hN)
  have hne : ((Y : Set B.X) ∩ R).Nonempty :=
    Y.isIrreducible.2 _ _ (ho.inter he) (P.isOpen.inter hN) (Y.isIrreducible.2 _ _ ho he ho' he')
      ⟨π v,v.property.2,v.property.1,(show v ∈ π ⁻¹' N from hNT.symm ▸ hv)⟩
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨_,hyR,hyY,a,hTest,g,rfl,hg,hS⟩ := mem_closure_iff.mp (hY hx) _ hR hx'
  have hg' := hg.in_centers hF hf (ha a g hg.plot hTest.self) hTest hS
  have hm : ∀ᶠ t in 𝓝 0, g t ∈ P.U ∩ (Y : Set B.X) := by
    filter_upwards [hg.plot.eventually_of_near (B.M.near_of_isOpen hR hyR),hg'] with t ht ht'
    exact ⟨ht.2.1,hOD ⟨subset_closure ht',ht.1.1⟩⟩
  let b : Vec d → P.piece.B.X := fun t =>
    if h : g t ∈ P.U ∩ (Y : Set B.X) then ⟨g t,h⟩ else ⟨g 0,hm.self_of_nhds⟩
  have hgb : π ∘ b =ᶠ[𝓝 0] g := hm.mono fun t ht => by
    change P.piece.val (b t) = _
    simp only [b,dif_pos ht]
    rfl
  have h₀ : π (b 0) = g 0 := hgb.eq_of_nhds
  have hg'' : MovingLeaf (B := P.piece.B) (C := C) (fun x y => U (π x) (π y))
      (p ∘ π) (f ∘ π) (fun i => a i ∘ π) b := by
    refine ⟨?_,hg.immersion.congr (hgb.symm.fun_comp _),?_,?_,?_⟩
    · change B.M.Plot (π ∘ b)
      obtain ⟨j,hj,ha⟩ := hg.plot
      exact ⟨j,(hgb.and hj).mono (fun _ h => h.1.symm ▸ h.2),ha.congr (hgb.symm.fun_comp (B.M.chart j))⟩
    · filter_upwards [hgb,hg.horizontal] with t h hh
      exact (congrArg₂ U h₀ h).trans hh
    · filter_upwards [hgb,hg.parameter] with t h hh
      exact (congrArg p h).trans (hh.trans (congrArg p h₀.symm))
    intro i
    have h : (a i ∘ π) ∘ b =ᶠ[𝓝 0] a i ∘ g := hgb.fun_comp _
    rw [h.fderiv_eq]
    exact hg.active i
  have htr : b 0 ∈ T := hNT ▸ (show π (b 0) ∈ N from h₀.symm ▸ hyR.2.2)
  obtain ⟨W,hW,heq⟩ := hq (b 0)
  have ht' := heq.self_of_nhds
  have hn := hg''.propagate (hF.pullback P.piece.regular) (hf.comp P.piece.regular) W
    (ha a (π ∘ W.g) (P.piece.regular.preservesPlots W.plot)
      (by rw [Function.comp_apply,W.center,h₀];exact hTest.self)) hW (by
      filter_upwards [heq] with t hh
      have hmax := ht _ htr (W.g t)
      rw [W.center] at ht'
      exact Nat.le_of_add_le_add_right (show _ + H (b 0) ≤ _ + H (b 0) from
        (ht'.trans hh.symm).le.trans (Nat.add_le_add_left hmax _)))
  have hd' : DenseRange (f ∘ π) := by
    intro y
    rw [show closure (range (f ∘ π)) = closure (f '' (Y : Set B.X)) from closure_projected_range hf P.piece]
    exact hy y
  have hne' : π (b 0) ∈ E := h₀.symm ▸ hyR.1.2
  have ht : B.M.Near (π (b 0)) (fun z => B.M.Near z (Test a)) := h₀.symm ▸ twice_near hTest
  obtain ⟨y,⟨⟨hy,hTest'⟩,k,hk,hL⟩,hfull⟩ := generic_near (hf.comp P.piece.regular) hd' V
    (((P.piece.B.M.near_of_isOpen (he.preimage P.piece.regular.continuous) hne').and (P.piece.regular.preimage_near ht)).and hn)
  have hL' : MovingLeaf (B := B) (C := C) U p f a (π ∘ k) :=
    ⟨P.piece.regular.preservesPlots hL.plot,hL.immersion,hL.horizontal,hL.parameter,hL.active⟩
  refine ⟨π y,⟨a,hTest',π ∘ k,congrArg π hk,hL',?_⟩,hy.2,hfull⟩
  exact (hL'.plot.eventually_of_near (B.M.near_of_isOpen he (show π (k 0) ∈ E from hk.symm ▸ hy))).mono
    (fun t ht => hEY ⟨(k t).property.2,ht.1⟩)

end
end ZilberPink.Coordinates.HorizontalDimension
