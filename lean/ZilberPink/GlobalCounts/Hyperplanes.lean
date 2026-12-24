import ZilberPink.Isolation.Slices

/-! # Intersections with homogeneous hyperplanes -/

namespace ZilberPink.Coordinates.LinearDegree
open Set
noncomputable section

abbrev Rows (m n : ℕ) := (Fin m × Fin n) → ℂ
abbrev Pol (m n : ℕ) := MvPolynomial (Fin m × Fin n) ℂ

private def plane (B : ModelObj) (v : Vec B.n) : Set B.X :=
  {x | ∑ j, v j * B.M.rep x j = 0}

def planes (B : ModelObj) {m : ℕ} (v : Rows m B.n) : Set B.X :=
  {x | ∀ i, ∑ j, v (i,j) * B.M.rep x j = 0}

end
end ZilberPink.Coordinates.LinearDegree

/-!
# One hyperplane section for a countable family

Use a pencil of hyperplanes whose ratio is nonconstant on each
positive-dimensional member. Its image misses at most finitely
many values on each member, even if the base is not complete.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set MvPolynomial
open scoped Matrix
open private CommonCuts.Cuts from ZilberPink.Isolation.Slices
noncomputable section
variable {n : ℕ} {B : ModelObj}

private def row (v : Vec n) := ∑ j, C (v j) * X j

private theorem eval_row (v w : Vec n) : eval w (row v) = v ⬝ᵥ w := by
  simp only [row, map_sum, map_mul, eval_C, eval_X, dotProduct]

private theorem plane_closed (v : Vec B.n) : IsClosed (plane B v) := by
  refine (B.M.closed_iff _).mpr ⟨{w | v ⬝ᵥ w = 0}, ⟨⟨{row v}, ?_⟩, ?_⟩, rfl⟩
  · simp only [mem_singleton_iff, forall_eq, eval_row]
  intro w hw a _
  change v ⬝ᵥ (a • w) = 0
  rw [dotProduct_smul, show v ⬝ᵥ w = 0 from hw, smul_zero]

private def ratio (B : ModelObj) (u v : Vec B.n) (x : B.X) : AffineLine.Space ∅ :=
  AffineLine.of (u ⬝ᵥ B.M.rep x / (v ⬝ᵥ B.M.rep x)) (by simp)

private theorem regular_ratio (u v : Vec B.n) (hv : ∀ x, v ⬝ᵥ B.M.rep x ≠ 0) :
    B.M.RegularInCharts (AffineLine.model ∅) (ratio B u v) := by
  intro x
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  refine ⟨_,j,0,![1, row u],![1, row v],B.M.isOpen_chartDomain j,hj,fun y hy => ⟨hy,one_ne_zero,?_⟩⟩
  have he (w : Vec B.n) : eval (B.M.chart j y) (row w) = (w ⬝ᵥ B.M.rep y) / B.M.rep y j := by
    rw [eval_row]
    simp only [dotProduct, ProjectiveModel.chart, ← mul_div_assoc, Finset.sum_div]
  intro k
  rw [AffineLine.chart_zero, ratio, AffineLine.coord_of]
  fin_cases k
  · simp
  change eval _ (row v) ≠ 0 ∧ _ = eval _ (row u) / eval _ (row v)
  rw [he,he,div_div_div_cancel_right₀ hy]
  exact ⟨div_ne_zero (hv y) hy, rfl⟩

/-- On the open where the denominator does not vanish, the pencil gives
a regular map to the line. The lifted member has unchanged dimension. -/
private theorem pencil (W : Subvariety B.X) {x : B.X} (hx : x ∈ (W : Set B.X))
    (u v : Vec B.n) (hv : v ⬝ᵥ B.M.rep x ≠ 0) :
    ∃ (P : SmoothPiece B (whole B.X)) (T : Subvariety P.B.X) (a : P.B.X) (g : P.B.X → AffineLine.Space ∅),
      P.regular.imageClosure T = W ∧ a ∈ (T : Set P.B.X) ∧ P.val a = x ∧
      P.B.M.RegularInCharts (AffineLine.model ∅) g ∧
      ∀ y t, P.val y ∈ plane B (u - t • v) ↔ AffineLine.coord (g y) = t := by
  let U := (plane B v)ᶜ
  have ho : IsOpen U := (plane_closed v).isOpen_compl
  letI := B.irreducible_openPart ho ⟨x,hv⟩
  let P : SmoothPiece B (whole B.X) :=
    ⟨B.openPart ho, Subtype.val, (B.M.sameCoordinates_restrictOpen ho).regular,
     Topology.IsEmbedding.subtypeVal,U,ho,Subtype.range_val.trans (inter_univ _).symm⟩
  let a : P.B.X := ⟨x,hv⟩
  obtain ⟨T,hT,ha⟩ := OrbitLoss.lift_on_piece P (le_whole W) (x:=a) hx
  refine ⟨P,T,a,ratio P.B u v,hT,ha,rfl,regular_ratio (B:=P.B) u v (fun y => y.property),?_⟩
  intro y t
  change (u - t • v) ⬝ᵥ B.M.rep y.val = 0 ↔ (u ⬝ᵥ B.M.rep y.val) / (v ⬝ᵥ B.M.rep y.val) = t
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero, div_eq_iff (show v ⬝ᵥ B.M.rep y.val ≠ 0 from y.property)]

private theorem lower (u : Vec B.n) (Y : Subvariety B.X) (x : B.X)
    (hx : x ∈ (Y : Set B.X)) (hu : x ∈ plane B u) :
    ∃ T ≤ Y, (T : Set B.X) ⊆ plane B u ∧ x ∈ (T : Set B.X) ∧ sdim Y ≤ sdim T + 1 := by
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  obtain ⟨P,W,a,g,hw,ha,he,hg,h⟩ := pencil Y hx u (Pi.single j 1) (by simpa using hj)
  letI := P.B.M.noetherian
  letI := (AffineLine.model ∅).t1
  let D := (W : Set P.B.X) ∩ g ⁻¹' {g a}
  have hD : IsClosed D := W.isClosed.inter (isClosed_singleton.preimage hg.continuous)
  obtain ⟨Z,hz,haz⟩ := exists_maximal_inside hD (show point a ∈ inside D from singleton_subset_iff.mpr ⟨ha,rfl⟩)
  have ht := hg.fiber_dim (Y:=W) (t:=g a) hz
  have hd := (sdim_strictMono (AffineLine.smooth ∅).1).monotone (le_whole (hg.imageClosure W))
  rw [AffineLine.sdim_whole] at hd
  have h' y : P.val y ∈ plane B u ↔ AffineLine.coord (g y) = 0 := by simpa only [zero_smul,sub_zero] using h y 0
  refine ⟨P.regular.imageClosure Z,?_,?_,he ▸ subset_closure (mem_image_of_mem _ (singleton_subset_iff.mp haz)),?_⟩
  · rw [← hw]
    exact closure_mono (image_mono (hz.1.trans inter_subset_left))
  · refine closure_minimal ?_ (plane_closed u)
    rintro _ ⟨y,hy,rfl⟩
    apply (h' _).mpr
    rw [show g y = g a from (hz.1 hy).2]
    exact (h' _).mp (he.symm ▸ hu)
  rw [← hw, CodimensionTest.dim_piece, CodimensionTest.dim_piece]
  omega

private theorem misses (W : Subvariety B.X) {x : B.X} (hx : x ∈ (W : Set B.X))
    (u v : Vec B.n) (hv : v ⬝ᵥ B.M.rep x ≠ 0)
    (hn : ∀ t : ℂ, ¬ (W : Set B.X) ⊆ plane B (u - t • v)) :
    {t : ℂ | ¬ ((W : Set B.X) ∩ plane B (u - t • v)).Nonempty}.Finite := by
  obtain ⟨P,T,_,g,hT,_,_,hg,h⟩ := pencil W hx u v hv
  let E := g '' (T : Set P.B.X)
  rcases hg.finite_or_cofinite_image (AffineLine.sdim_whole ∅).le T.isClosed with he | he
  · letI := he.to_subtype
    letI := (AffineLine.model ∅).t1
    obtain ⟨t,ht⟩ := Cover.one_member T.isIrreducible (fun t : E => g ⁻¹' {t.val})
      (fun _ => isClosed_singleton.preimage hg.continuous)
      (fun y hy => ⟨⟨g y,mem_image_of_mem _ hy⟩,rfl⟩)
    exfalso
    apply hn (AffineLine.coord t.val)
    rw [← hT]
    refine closure_minimal ?_ (plane_closed _)
    rintro _ ⟨y,hy,rfl⟩
    exact (h y _).mpr (congrArg AffineLine.coord (ht hy))
  refine (he.image AffineLine.coord).subset fun t ht => ⟨AffineLine.of t (by simp),?_,rfl⟩
  rintro ⟨y,hy,heq⟩
  exact ht ⟨P.val y,hT ▸ subset_closure (mem_image_of_mem _ hy), (h y t).mpr (congrArg AffineLine.coord heq)⟩

private theorem avoid {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ι κ : Type} [Countable ι] [Countable κ] (f : ι → E → ℂ) (g : κ → E → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) univ) (hn : ∀ i, ∃ x, f i x ≠ 0)
    (hg : ∀ i, AnalyticOnNhd ℂ (g i) univ) (hm : ∀ i, ∃ x, g i x ≠ 0) :
    ∃ x, (∀ i, f i x ≠ 0) ∧ (∀ i, g i x ≠ 0) := by
  let a := Sum.elim f g
  have ha (i) : AnalyticOnNhd ℂ (a i) univ := Sum.casesOn i hf hg
  have hb (i) : ∃ x, a i x ≠ 0 := Sum.casesOn i hn hm
  let D := fun i => {x | a i x ≠ 0}
  have ho (i) : IsOpen (D i) := isOpen_ne_fun (continuousOn_univ.mp (ha i).continuousOn) continuous_const
  have hd (i) : Dense (D i) := by
    refine dense_iff_inter_open.mpr fun V hV ⟨x,hx⟩ => ?_
    by_contra h
    have he : a i =ᶠ[nhds x] 0 := (hV.eventually_mem hx).mono fun y hy => by
      by_contra hn
      exact h ⟨y,hy,hn⟩
    obtain ⟨y,hy⟩ := hb i
    exact hy ((ha i).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ x) he (mem_univ y))
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨x,fun i => mem_iInter.mp hx (.inl i),fun i => mem_iInter.mp hx (.inr i)⟩

private theorem pick_row {ι : Type} [Countable ι] (a : ι → Vec n) (ha : ∀ i, a i ≠ 0)
    {F : Set (MvPolynomial (Fin n) ℂ)} (hf : F.Countable) (hn : ∀ f ∈ F, f ≠ 0) :
    ∃ u, (∀ f ∈ F, eval u f ≠ 0) ∧ (∀ i, u ⬝ᵥ a i ≠ 0) := by
  letI := hf.to_subtype
  have h (p : MvPolynomial (Fin n) ℂ) : AnalyticOnNhd ℂ (fun y => eval y p) univ :=
    fun _ _ => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  have he (p : F) : ∃ u, eval u p.val ≠ 0 := by
    by_contra! hx
    exact hn _ p.property (MvPolynomial.funext fun x => (hx x).trans (map_zero _).symm)
  have hr (i) : ∃ u, eval u (row (a i)) ≠ 0 := by
    obtain ⟨j,hj⟩ := Segre.exists_nonzero (ha i)
    exact ⟨Pi.single j 1, by simpa only [eval_row,dotProduct_single_one] using hj⟩
  obtain ⟨u,hu,hv⟩ := avoid (fun p : F => fun y => eval y p.val) (fun i y => eval y (row (a i)))
    (fun _ => h _) he (fun _ => h _) hr
  exact ⟨u,fun _ hf => hu ⟨_,hf⟩, fun i => by simpa only [eval_row,dotProduct_comm (a i)] using hv i⟩

private theorem pick_value {D : Set ℂ} (hD : D.Countable) {F : Set (MvPolynomial (Fin n) ℂ)}
    (hF : F.Countable) {u : Vec n} (hu : ∀ f ∈ F, eval u f ≠ 0) (v : Vec n) :
    ∃ t : ℂ, t ∉ D ∧ ∀ f ∈ F, eval (u - t • v) f ≠ 0 := by
  letI := hD.to_subtype
  letI := hF.to_subtype
  let f (p : F) (t : ℂ) := eval (u - t • v) p.val
  have hf p : AnalyticOnNhd ℂ (f p) univ := by
    intro x _
    exact AnalyticAt.aeval_mvPolynomial (fun j => analyticAt_const.sub (analyticAt_id.mul analyticAt_const)) p.val
  have hn p : ∃ x, f p x ≠ 0 := ⟨0, by simpa [f] using hu p.val p.property⟩
  obtain ⟨t,ht,he⟩ := avoid f (fun d : D => fun t => t - d.val) hf hn
    (fun _ _ _ => analyticAt_id.sub analyticAt_const) (fun d => ⟨1+d.val, by simp⟩)
  exact ⟨t,fun h => he ⟨_,h⟩ (sub_self t),fun _ h => ht ⟨_,h⟩⟩

/-- One row works simultaneously for the whole countable family and
avoids a prescribed countable collection of proper polynomial loci. -/
private theorem one (B : ModelObj) {A : Set (Subvariety B.X)} (hc : A.Countable)
    {F : Set (MvPolynomial (Fin B.n) ℂ)} (hf : F.Countable) (hn : ∀ f ∈ F, f ≠ 0) :
    ∃ v : Vec B.n, (∀ f ∈ F, eval v f ≠ 0) ∧ CommonCuts.Cuts A 1 (plane B v) ∧
      ∀ W ∈ A, 0 < sdim W → ((W : Set B.X) ∩ plane B v).Nonempty := by
  classical
  letI := hc.to_subtype
  choose x hx using fun W : A => W.val.isIrreducible.1
  obtain ⟨v,_,hv⟩ := pick_row (fun W => B.M.rep (x W)) (fun W => B.M.nonzero (x W)) hf hn
  let I := {W : A // 0 < sdim W.val}
  have hy (W : I) : ∃ y ∈ (W.val.val : Set B.X), y ≠ x W.val := by
    by_contra! h
    have hle : W.val.val ≤ point (x W.val) := h
    exact W.property.not_ge (((sdim_strictMono B.smooth.1).monotone hle).trans_eq (B.point_dim _))
  choose y hy hne using hy
  let r (W : I) := (v ⬝ᵥ B.M.rep (y W)) / (v ⬝ᵥ B.M.rep (x W.val))
  let b (W : I) := B.M.rep (y W) - r W • B.M.rep (x W.val)
  have hb (W : I) : b W ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    have hr : r W ≠ 0 := fun hr => B.M.nonzero (y W) (by simpa [hr] using he)
    exact hne W (B.M.injective _ _ _ hr he)
  obtain ⟨u,hu,hu'⟩ := pick_row b hb hf hn
  let p (t : ℂ) := plane B (u - t • v)
  have he (t : ℂ) (z : B.X) (hz : z ∈ p t) : u ⬝ᵥ B.M.rep z = t * (v ⬝ᵥ B.M.rep z) := by
    change (u - t • v) ⬝ᵥ B.M.rep z = 0 at hz
    simpa only [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero] using hz
  let D (W : I) := {t | ¬ ((W.val.val : Set B.X) ∩ p t).Nonempty}
  have hd (W : I) : (D W).Finite := by
    apply misses _ (hx W.val) u v (hv W.val)
    intro t ht
    apply hu' W
    simp only [b,dotProduct_sub,dotProduct_smul,smul_eq_mul,he t _ (ht (hy W)),he t _ (ht (hx W.val))]
    rw [mul_left_comm,show r W * (v ⬝ᵥ B.M.rep (x W.val)) = v ⬝ᵥ B.M.rep (y W) from
      div_mul_cancel₀ _ (hv W.val),sub_self]
  let c (W : A) := (u ⬝ᵥ B.M.rep (x W)) / (v ⬝ᵥ B.M.rep (x W))
  obtain ⟨t,ht,ht'⟩ := pick_value ((countable_range c).union (countable_iUnion fun W => (hd W).countable)) hf hu v
  refine ⟨u-t • v,ht',⟨plane_closed _,?_,lower _⟩,?_⟩
  · intro W hW T hT hD
    have hlt : T < W := lt_of_le_of_ne hT (by
      rintro rfl
      let i : A := ⟨T,hW⟩
      exact ht (.inl ⟨i,(div_eq_iff (hv i)).mpr (he _ _ (hD (hx i)))⟩))
    have := sdim_strictMono B.smooth.1 hlt
    omega
  intro W hW hp
  exact by_contra fun h => ht (.inr (mem_iUnion.mpr ⟨⟨⟨W,hW⟩,hp⟩,h⟩))

end
end ZilberPink.Coordinates.LinearDegree

/-! # Simultaneous linear sections

Before choosing a row, specialize the remaining rows separately for each
polynomial at a tuple where it is nonzero. Avoidance in the first row
then leaves a countable family of nonzero polynomials in the other rows.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set MvPolynomial CommonCuts
open private Cuts components from ZilberPink.Isolation.Slices
noncomputable section

variable {m n : ℕ}

private def stack {α : Type} (v : Fin n → α) (w : Fin m × Fin n → α) :
    Fin (m+1) × Fin n → α := fun ij => Fin.cases (v ij.2) (fun i => w (i,ij.2)) ij.1

private theorem planes_stack (B : ModelObj) (v : Vec B.n) (w : Rows m B.n) :
    planes B (stack v w) = plane B v ∩ planes B w := by
  ext x
  exact Fin.forall_fin_succ

private theorem eval_stack {ι : Type} (u : ι → ℂ)
    (v : Fin n → MvPolynomial ι ℂ) (w : Fin m × Fin n → MvPolynomial ι ℂ)
    (p : Pol (m+1) n) :
    eval u (bind₁ (stack v w) p) = eval (stack (fun i => eval u (v i)) (fun i => eval u (w i))) p := by
  have h : (fun i => eval u (stack v w i)) = stack (fun i => eval u (v i)) (fun i => eval u (w i)) := by
    funext ⟨i,j⟩
    exact Fin.cases rfl (fun _ => rfl) i
  rw [← h]
  exact aeval_bind₁ u _ p

private theorem witness {p : Pol (m+1) n} (hp : p ≠ 0) :
    ∃ v : Vec n, ∃ w : Rows m n, eval (stack v w) p ≠ 0 := by
  by_contra! h
  apply hp
  refine MvPolynomial.funext fun a => ?_
  have he : stack (fun j => a (0,j)) (fun ij => a (ij.1.succ,ij.2)) = a := by
    funext ⟨i,j⟩
    exact Fin.cases rfl (fun _ => rfl) i
  rw [map_zero, ← he]
  exact h _ _

variable (B : ModelObj)
local notation "Var" => Subvariety B.X

private theorem exists_planes (m : ℕ) {A : Set Var} (hA : A.Countable)
    {F : Set (Pol m B.n)} (hF : F.Countable) (hf : ∀ p ∈ F, p ≠ 0) :
    ∃ v : Rows m B.n, (∀ p ∈ F, eval v p ≠ 0) ∧ Cuts A m (planes B v) ∧
      ∀ W ∈ A, sdim W = m → ((W : Set B.X) ∩ planes B v).Nonempty := by
  classical
  letI := B.M.noetherian
  have hm := (sdim_strictMono B.smooth.1).monotone
  induction m generalizing A with
  | zero =>
    refine ⟨0,?_,?_⟩
    · intro p hp he
      exact hf p hp (MvPolynomial.funext fun a => by rw [Subsingleton.elim a 0, he, map_zero])
    have he : planes B (0 : Rows 0 B.n) = univ := by ext x; simp [planes]
    rw [he]
    exact ⟨⟨isClosed_univ,fun _ _ _ h _ => by simpa using hm h,
      fun Y x hx _ => ⟨Y,le_rfl,subset_univ _,hx,by omega⟩⟩,
      fun W _ _ => by simpa using W.isIrreducible.1⟩
  | succ m ih =>
    letI := hF.to_subtype
    choose v₀ w₀ h₀ using fun p : F => witness (hf p.val p.property)
    let first (p : F) := bind₁ (stack X (fun i => C (w₀ p i))) p.val
    have hfirst (p : F) (v : Vec B.n) : eval v (first p) = eval (stack v (w₀ p)) p.val := by
      simp only [first,eval_stack,eval_C,eval_X]
    obtain ⟨v,hv,hu,hw⟩ := one B hA (countable_range first) (by
      rintro _ ⟨p,rfl⟩ he
      exact h₀ p (by rw [← hfirst,he,map_zero]))
    let rest (p : F) := bind₁ (stack (fun i => C (v i)) X) p.val
    have hrest (p : F) (w : Rows m B.n) : eval w (rest p) = eval (stack v w) p.val := by
      simp only [rest,eval_stack,eval_C,eval_X]
    let D := ⋃ W ∈ A, components W (plane B v)
    have hD : D.Countable := hA.biUnion fun W _ =>
      (finite_maximalMembers_inside (W.isClosed.inter hu.1)).countable
    obtain ⟨w,hw',ht,hz⟩ := ih hD (countable_range rest) (by
      rintro _ ⟨p,rfl⟩ he
      exact hv _ (mem_range_self p) (by rw [hfirst,← hrest,he,map_zero]))
    refine ⟨stack v w,fun p hp => ?_,?_⟩
    · exact (hrest ⟨p,hp⟩ w) ▸ hw' (rest ⟨p,hp⟩) (mem_range_self _)
    rw [planes_stack]
    refine ⟨⟨hu.1.inter ht.1,?_,?_⟩,?_⟩
    · intro W hW T htw hT
      obtain ⟨Z,hZ,hle⟩ := exists_maximal_inside (W.isClosed.inter hu.1)
        (show T ∈ inside _ from subset_inter htw (hT.trans inter_subset_left))
      have h₁ := hu.2.1 W hW Z (hZ.1.trans inter_subset_left) (hZ.1.trans inter_subset_right)
      have h₂ := ht.2.1 Z (mem_iUnion₂.mpr ⟨W,hW,hZ⟩) T hle (hT.trans inter_subset_right)
      omega
    · rintro Y x hx ⟨hv,hw⟩
      obtain ⟨Z,hzy,hzv,hxz,h₁⟩ := hu.2.2 Y x hx hv
      obtain ⟨T,htz,htw,hxt,h₂⟩ := ht.2.2 Z x hxz hw
      exact ⟨T,htz.trans hzy,subset_inter (Subset.trans htz hzv) htw,hxt,by omega⟩
    intro W hW he
    obtain ⟨x,hx,hxv⟩ := hw W hW (by omega)
    obtain ⟨T,htw,htv,_,hl⟩ := hu.2.2 W x hx hxv
    obtain ⟨Z,hZ,hle⟩ := exists_maximal_inside (W.isClosed.inter hu.1)
      (show T ∈ inside _ from subset_inter htw htv)
    have h₁ := hm hle
    have h₂ := hu.2.1 W hW Z (hZ.1.trans inter_subset_left) (hZ.1.trans inter_subset_right)
    obtain ⟨y,hy,hyw⟩ := hz Z (mem_iUnion₂.mpr ⟨W,hW,hZ⟩) (by omega)
    exact ⟨y,(hZ.1 hy).1,(hZ.1 hy).2,hyw⟩

end
end ZilberPink.Coordinates.LinearDegree
