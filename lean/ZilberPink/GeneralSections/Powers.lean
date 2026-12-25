import ZilberPink.BKUAnchorDiagonal
import ZilberPink.GeneralSections.Incidence
import ZilberPink.GeneralSections.Interpolation
import ZilberPink.Geometric.Factors
import ZilberPink.Plucker

/-!
# Interpolation on powers of a projective model

At k+1 distinct points, products of k linear forms realize independent
conditions. The diagonal map into the k-fold Segre product turns these
products into hyperplanes. No general position of the points is required.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set ModelObj OwnEnvelope
open scoped Matrix
open private exists_minor minor_eval from ZilberPink.GeneralSections.Interpolation
noncomputable section

private theorem product_form (B D : ModelObj) (v : Vec B.n) (w : Vec D.n) :
    ∃ f : Vec (B.product D).n, ∀ z : (B.product D).X,
      f ⬝ᵥ (B.product D).M.rep z = (v ⬝ᵥ B.M.rep z.fst) * (w ⬝ᵥ D.M.rep z.snd) := by
  let f (i : Fin B.n) (j : Fin D.n) : Vec (B.product D).n :=
    Pi.single (Segre.index i j) (v i * w j)
  refine ⟨∑ i, ∑ j, f i j, fun z => ?_⟩
  have he (i : Fin B.n) (j : Fin D.n) : f i j ⬝ᵥ (B.product D).M.rep z =
      (v i * B.M.rep z.fst i) * (w j * D.M.rep z.snd j) := by
    change Pi.single _ _ ⬝ᵥ (B.M.segre D.M).rep z = _
    rw [single_dotProduct, B.M.segre_rep_index D.M z i j]
    ring
  simp only [sum_dotProduct, he]
  exact (Finset.sum_mul_sum ..).symm

private theorem tuple_form (B : ModelObj) (k : ℕ) (g : Fin k → Vec B.n) :
    ∃ f : Vec (origin.power B k).n, ∀ z : (origin.power B k).X,
      f ⬝ᵥ (origin.power B k).M.rep z = ∏ i, g i ⬝ᵥ B.M.rep (origin.slot B k i z) := by
  induction k with
  | zero =>
    let x := Classical.arbitrary origin.X
    obtain ⟨i, hi⟩ := Segre.exists_nonzero (origin.M.nonzero x)
    refine ⟨Pi.single i (origin.M.rep x i)⁻¹, fun z => ?_⟩
    rw [Fin.prod_univ_zero]
    change Pi.single _ _ ⬝ᵥ origin.M.rep z = 1
    rw [Subsingleton.elim (α := origin.X) z x, single_dotProduct]
    exact inv_mul_cancel₀ hi
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih (Fin.tail g)
    obtain ⟨e, he⟩ := product_form (origin.power B k) B f (g 0)
    refine ⟨e, fun z => ?_⟩
    rw [Fin.prod_univ_succ]
    exact (he z).trans ((mul_comm _ _).trans (congrArg (_ * ·) (hf z.fst)))

private def tupleRows (B : ModelObj) (k : ℕ) (z : (origin.power B k).X) :
    Matrix (Fin k) (Fin B.n) ℂ := fun i => B.M.rep (origin.slot B k i z)

private theorem tuple_minors (B : ModelObj) (k : ℕ) (q : Fin k → Fin B.n) :
    ∃ e : Vec (origin.power B k).n, ∀ z,
      ((tupleRows B k z).submatrix id q).det = e ⬝ᵥ (origin.power B k).M.rep z := by
  classical
  choose f hf using fun σ : Equiv.Perm (Fin k) =>
    tuple_form B k (fun i => Pi.single (q (σ i)) 1)
  refine ⟨∑ σ, ((Equiv.Perm.sign σ : ℤ) : ℂ) • f σ, fun z => ?_⟩
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul, hf, single_one_dotProduct]
  rfl

private theorem separate (B : ModelObj) {x y : B.X} (h : x ≠ y) :
    ∃ v : Vec B.n, v ⬝ᵥ B.M.rep x ≠ 0 ∧ v ⬝ᵥ B.M.rep y = 0 := by
  obtain ⟨a, b, _, he⟩ := exists_minor h
  rw [minor_eval] at he
  refine ⟨Pi.single a (B.M.rep y b) - Pi.single b (B.M.rep y a), ?_⟩
  simp only [sub_dotProduct, single_dotProduct]
  exact ⟨by simpa only [mul_comm] using he, by ring⟩

/-- Interpolation by products of hyperplanes, one through each other point. -/
private theorem diagonal_independent (B : ModelObj) (k : ℕ) (x : Fin (k+1) → B.X)
    (hx : Function.Injective x) :
    LinearIndependent ℂ (fun i => (origin.power B k).M.rep (diagonal B k (x i))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  choose g hg hg' using fun j : Fin k => separate B (hx.ne (Fin.succAbove_ne i j).symm)
  obtain ⟨f, hf⟩ := tuple_form B k g
  have he (l : Fin (k+1)) : f ⬝ᵥ (origin.power B k).M.rep (diagonal B k (x l)) =
      ∏ j, g j ⬝ᵥ B.M.rep (x l) := by simp only [hf, slot_diagonal]
  have hsum := congrArg (fun v => f ⬝ᵥ v) hc
  simp only [dotProduct_sum, dotProduct_smul, he, smul_eq_mul, dotProduct_zero] at hsum
  rw [Finset.sum_eq_single i] at hsum
  · exact (mul_eq_zero.mp hsum).resolve_right (Finset.prod_ne_zero_iff.mpr fun j _ => hg j)
  · intro l _ hl
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hl
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (hg' j), mul_zero]
  · simp

/-- A nonzero polynomial vanishes on all row tuples whose common section
contains the distinct entries of a configuration in a specified small locus. -/
theorem many_obstruction (B : ModelObj) (d : ℕ) {m : ℕ} {T : Subvariety (origin.power B (d+2)).X}
    (hd : sdim T < ((d+2)*m : ℕ)) :
    ∃ p : Pol m (origin.power B (d+1)).n, p ≠ 0 ∧ ∀ v z, z ∈ (T : Set (origin.power B (d+2)).X) →
      Function.Injective (fun i => origin.slot B (d+2) i z) →
      (∀ i, diagonal B (d+1) (origin.slot B (d+2) i z) ∈ planes (origin.power B (d+1)) v) →
      MvPolynomial.eval v p = 0 := by
  let S := origin.power B (d+2)
  let D := origin.power B (d+1)
  let g := origin.param B (d+2)
  let f := fun i => diagonal B (d+1) ∘ origin.slot B (d+2) i
  let hf := S.regular_powerMap origin D (origin.param_regular B (d+2))
    (fun i => (diagonal_regular B (d+1)).comp (origin.slot_regular B (d+2) i))
  obtain ⟨p, hp, h⟩ := minor_obstruction (B := origin.power D (d+2)) (tupleRows D (d+2))
    (tuple_minors D (d+2)) ((hf.sdim_imageClosure_le T).trans_lt hd)
  refine ⟨p, hp, fun v z hz hi hv => ?_⟩
  let y := S.powerMap origin D g f z
  let A := tupleRows D (d+2) y
  have he (i : Fin (d+2)) : A i = D.M.rep (diagonal B (d+1) (origin.slot B (d+2) i z)) :=
    congrArg D.M.rep (S.slot_powerMap origin D g f i z)
  refine h v y (subset_closure ⟨z, hz, rfl⟩) ?_ ?_
  · have hm : LinearIndependent ℂ A.transpose.col := by
      change LinearIndependent ℂ (fun i => A i)
      simp only [he]
      exact diagonal_independent B (d+1) _ hi
    by_contra! hn
    apply Plucker.minors_ne_zero hm
    ext q
    change (A.submatrix id q).transpose.det = 0
    rw [Matrix.det_transpose]
    exact hn q
  intro i
  ext j
  change A j ⬝ᵥ (fun l => v (i, l)) = 0
  rw [he, dotProduct_comm]
  exact hv j i

end
end ZilberPink.Coordinates.LinearDegree

namespace ZilberPink.Coordinates.Variation
open Set
open private LinearDegree.lower LinearDegree.plane from ZilberPink.GlobalCounts.Hyperplanes

/-- If there are only countably many members of dimension at least m
below a monodromy orbit threshold, they all have dimension m. Slice
through a very general point in a smooth open so that the monodromy
rank on the slice is bounded by the rank on the original member. -/
theorem dim_of_countable_rank_loss {B : ModelObj} {r m : ℕ} (V : Variation B.M r) {b : ℤ}
    (hs : {Z : Subvariety B.X | (m : ℤ) ≤ sdim Z ∧ V.restrictedMonodromyRank Z < b}.Countable)
    {Y : Subvariety B.X} (hm : (m : ℤ) ≤ sdim Y) (hb : V.restrictedMonodromyRank Y < b) :
    sdim Y = m := by
  by_contra hn
  let P := AnchorSpread.piece B Y
  let A := {Z : Subvariety B.X | ((m : ℤ) ≤ sdim Z ∧ V.restrictedMonodromyRank Z < b) ∧ Z < Y}
  have hA : A.Countable := hs.mono (fun _ h => h.1)
  letI := B.M.locallyCompactSpace_points
  obtain ⟨x, hx, h⟩ := B.M.exists_avoiding_countable Y
    ((hA.image (fun Z => (Z : Set B.X))).insert P.Uᶜ) (by
      rintro D (rfl | ⟨Z, hZ, rfl⟩)
      · obtain ⟨u, hu, hu'⟩ := P.nonempty
        exact ⟨P.isOpen.isClosed_compl, fun hh => hh hu' hu⟩
      exact ⟨Z.isClosed, hZ.2.not_ge⟩)
  have hx' : x ∈ P.U := by
    by_contra ht
    exact h ⟨_, .inl rfl, ht⟩
  obtain ⟨a, ha⟩ := P.range_val.ge ⟨hx', hx⟩
  obtain ⟨y, hy, hyx⟩ : ∃ y ∈ (Y : Set B.X), y ≠ x := by
    by_contra! he
    have hh := (sdim_strictMono B.smooth.1).monotone (show Y ≤ point x from he)
    rw [B.point_dim] at hh
    omega
  obtain ⟨v, hv, hv'⟩ := LinearDegree.separate B hyx
  obtain ⟨Z, hZY, hZ, hxZ, hd⟩ := LinearDegree.lower v Y x hx hv'
  have hl : Z < Y := lt_of_le_of_ne hZY (fun he => hv (hZ (he.symm ▸ hy)))
  obtain ⟨T, hT, _⟩ := OrbitLoss.lift_on_piece P hZY (x := a) (ha.symm ▸ hxZ)
  have hr := (V.pullback P.regular).restrictedMonodromyRank_le T a
  rw [V.pullback_restrictedMonodromyRank P.regular T, hT,
    ← V.restrictedMonodromyRank_eq P.regular P.image_of_whole a] at hr
  have hz : Z ∈ A := ⟨⟨by omega, hr.trans_lt hb⟩, hl⟩
  exact h ⟨_, .inr ⟨Z, hz, rfl⟩, hxZ⟩

end ZilberPink.Coordinates.Variation
