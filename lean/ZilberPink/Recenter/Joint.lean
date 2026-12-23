import ZilberPink.Recenter.Frames

/-!
# The joint Lie algebra and the direct sum frame
-/

/-!
## Joint point Lie algebras with ternary quotients

At a factor of orbit dimension one, the point Lie algebra is simple.
One can prescribe a component of the joint Lie algebra there while
annihilating any finite collection of unrelated components.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension
open Coordinates Matrix Function Set HodgeSum
open scoped Matrix.Norms.Elementwise
noncomputable section

private theorem double_hat (u v x : Vec 3) :
    (Joint.hat u * Joint.hat v).mulVec x = dotProduct u x • v - dotProduct u v • x := by
  ext i
  fin_cases i <;> simp [Joint.hat, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

private theorem ternary_ideal (F : Frame) (h : F.rank = 1) (K : Submodule ℂ (Mat 3))
    (hk : K ≤ Joint.L F.polarized) (hn : K ≠ ⊥)
    (hb : ∀ X ∈ Joint.L F.polarized, ∀ Y ∈ K, X * Y - Y * X ∈ K) :
    Joint.L F.polarized ≤ K := by
  let A := (F.Q.map (algebraMap ℚ ℂ))⁻¹
  have ha : A.det ≠ 0 := (isUnit_nonsing_inv_det _ F.polarized.form_unit).ne_zero
  have hs : A.transpose = A := by
    simp only [A, transpose_nonsing_inv, SpinFull.form_symm F.polarized rfl]
  let U := K.comap (Joint.op F.Q)
  have he (u v : Vec 3) (hv : v ∈ U) : (Joint.op F.Q u).mulVec v ∈ U := by
    have hh := Joint.op_mem F.polarized h u
    change Joint.op F.Q _ ∈ K
    rw [Joint.op_bracket F.polarized.form_unit (Joint.lie_skew F.polarized hh)]
    exact hb _ hh _ hv
  obtain ⟨X, hX, hx⟩ : ∃ X ∈ K, X ≠ 0 := by
    by_contra! hbad
    exact hn (bot_unique fun X hX => hbad X hX)
  have hh := hk hX
  rw [Joint.lie_range F.polarized h] at hh ⊢
  obtain ⟨x, rfl⟩ := hh
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! hbad
    exact hx (by rw [show x = 0 from funext hbad, map_zero])
  rintro _ ⟨v, rfl⟩
  let u : Vec 3 := Pi.single i 1
  have hu := he (A.mulVec u) _ (he v x hX)
  have hA := Joint.hat_congruence A u
  rw [hs] at hA
  change (A * Joint.hat (A.mulVec u)).mulVec ((A * Joint.hat v).mulVec x) ∈ U at hu
  rw [mulVec_mulVec, ← mul_assoc, hA, smul_mul_assoc, smul_mulVec, double_hat] at hu
  have hm := (U.smul_mem_iff ha).mp hu
  have ht := U.add_mem hm (U.smul_mem (dotProduct u v) hX)
  rw [sub_add_cancel, show dotProduct u x = x i from single_one_dotProduct _ _] at ht
  exact (U.smul_mem_iff hi).mp ht

variable {ι : Type} [Fintype ι] {r : ℕ} {a : Fin r → ℤ} {Q : Square r ℚ} {B : Mat r}
    {F : ι → Frame} {P : ι → MTQuotient r 3} (h : Splits F P a B) (hB : Polarized 0 a Q B)

private def pairMap (P : ι → MTQuotient r 3) (i j : ι) : Mat r →ₗ[ℂ] Mat (3+3) :=
  (Transvection.blocks 3 3).comp ((P i).l.prod (P j).l)

include h in
private theorem pair_image (i j : ι) :
    MapsTo (pairMap P i j) (pointGroup 0 a B)
      (pointGroup 0 (Fin.append (F i).label (F j).label) (block (F i).H (F j).H)) ∧
    (Joint.L hB).map (pairMap P i j) = Joint.L ((F i).polarized.block (F j).polarized) := by
  have hc (k) : (P k).Compatible 0 a B (F k).label (F k).H := h.proj k
  have hh (k) : RegularHom (pointGroup 0 a B) (P k).l :=
    (P k).regularHom (fun _ hT => (hc k).respects_pointGroup hB.basis hT)
  have hp : RegularHom (pointGroup 0 a B) (pairMap P i j) := (hh i).sumMatrix (hh j)
  have ht (z : ℂ) (hz : z ≠ 0) : pairMap P i j (torusOperator 0 a B z) =
      torusOperator 0 (Fin.append (F i).label (F j).label) (block (F i).H (F j).H) z := by
    change block ((P i).l _) ((P j).l _) = _
    rw [(hc i).l_torusOperator hz, (hc j).l_torusOperator hz,
      torus_block 0 _ _ (F i).polarized.basis (F j).polarized.basis]
  refine ⟨hp.maps_pointGroup hB.basis ((F i).polarized.block (F j).polarized).basis ht, ?_⟩
  have he := hp.map_lieSpace hB.basis ((F i).polarized.block (F j).polarized).basis ht
  have hd : (fderiv ℂ (pairMap P i j) 1).toLinearMap = pairMap P i j :=
    congrArg ContinuousLinearMap.toLinearMap (pairMap P i j).toContinuousLinearMap.fderiv
  rwa [hd] at he

include h in
private theorem maps_onto (i : ι) : (Joint.L hB).map (P i).l = Joint.L (F i).polarized := by
  have hc : (P i).Compatible 0 a B (F i).label (F i).H := h.proj i
  exact hc.map_lieSpace hB.basis (F i).polarized.basis

include h in
private theorem respects (i : ι) {X : Mat r} (hx : X ∈ Joint.L hB) : (P i).Respects X := by
  have hc : (P i).Compatible 0 a B (F i).label (F i).H := h.proj i
  exact hc.respects_lie hB.basis hx

include h in
private theorem independent (i j : ι) (hi : (F i).rank = 1) (hn : ¬(F j).Matches (F i)) :
    ∃ X ∈ Joint.L hB, (P j).l X = 0 ∧ (P i).l X ≠ 0 := by
  let D := (F j).polarized
  let E := (F i).polarized
  have hu : Joint.axis D E ≠ ⊥ := by
    intro he
    have hl := Joint.increment D E
    rw [he, Filtered.rank_eq_zero_of_le bot_le] at hl
    have h₀ := (delta_bounds (F j).system (F i).system).1
    change 0 ≤ Joint.rank (D.block E) - (F i).rank at h₀
    change Joint.rank (D.block E) - (F j).rank = 0 at hl
    have hh := (F j).bounds
    have h₁ : (F j).rank = 1 := by omega
    exact hn ((Joint.rank_one_iff D E (F j).shape (F i).shape h₁ hi).mp (by omega))
  by_contra! he
  apply hu
  apply bot_unique
  intro T ht
  have hh := (Joint.mem_axis D E T).mp ht
  rw [← (pair_image h hB j i).2] at hh
  obtain ⟨X, hx, hX⟩ := hh
  have hh : ((P j).l X, (P i).l X) = (0, T) := Transvection.injective_blocks hX
  exact (Prod.mk.inj hh).2.symm.trans (he X hx (Prod.mk.inj hh).1)

private def supported (P : ι → MTQuotient r 3) (S : Finset ι) : Submodule ℂ (Mat r) where
  carrier := {X | X ∈ Joint.L hB ∧ ∀ j ∈ S, (P j).l X = 0}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => map_zero _⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, fun j hj => by rw [map_add, hx.2 j hj, hy.2 j hj, add_zero]⟩
  smul_mem' _ _ hx := ⟨Submodule.smul_mem _ _ hx.1, fun j hj => by rw [map_smul, hx.2 j hj, smul_zero]⟩

include h in
private theorem projects_bracket {X Y : Mat r} (hx : X ∈ Joint.L hB) (hy : Y ∈ Joint.L hB) (i : ι) :
    (P i).l (X * Y - Y * X) = (P i).l X * (P i).l Y - (P i).l Y * (P i).l X := by
  rw [map_sub, (P i).l_mul (respects h hB i hx), (P i).l_mul (respects h hB i hy)]

include h in
private theorem supported_bracket {S : Finset ι} {X Y : Mat r}
    (hx : X ∈ Joint.L hB) (hy : Y ∈ supported hB P S) : X * Y - Y * X ∈ supported hB P S := by
  refine ⟨(rational_pointGroup 0 a B hB.basis).commutator_mem_lie hx hy.1, fun j hj => ?_⟩
  rw [projects_bracket h hB hx hy.1, hy.2 j hj, mul_zero, zero_mul, sub_zero]

include h in
private theorem supported_onto (i : ι) (hi : (F i).rank = 1) (S : Finset ι)
    (hn : ∀ j ∈ S, ¬(F j).Matches (F i)) : Joint.L (F i).polarized ≤ (supported hB P S).map (P i).l := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [← maps_onto h hB i]
    exact Submodule.map_mono fun X hx => ⟨hx, by simp⟩
  | @insert j S _ ih =>
    specialize ih (fun k hk => hn k (Finset.mem_insert_of_mem hk))
    apply ternary_ideal (F i) hi
    · rw [← maps_onto h hB i]
      exact Submodule.map_mono fun X hx => hx.1
    · intro hz
      obtain ⟨X, hx, hej, hei⟩ := independent h hB i j hi (hn j (Finset.mem_insert_self ..))
      apply hei
      have hXi : (P i).l X ∈ Joint.L (F i).polarized := by rw [← maps_onto h hB i]; exact ⟨X, hx, rfl⟩
      apply Joint.central_zero (F i).polarized hi hXi
      intro Y hY
      obtain ⟨Z, hz', rfl⟩ := ih hY
      have hc := supported_bracket h hB hx hz'
      have hj : X * Z - Z * X ∈ supported hB P (insert j S) := by
        refine ⟨hc.1, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [projects_bracket h hB hx hz'.1, hej, zero_mul, mul_zero, sub_zero]
        exact hc.2 k hk
      have hi' : (P i).l (X * Z - Z * X) ∈ (supported hB P (insert j S)).map (P i).l := ⟨_, hj, rfl⟩
      rw [hz, Submodule.mem_bot, projects_bracket h hB hx hz'.1] at hi'
      exact (sub_eq_zero.mp hi').symm
    · intro X hx Y hy
      rw [← maps_onto h hB i] at hx
      obtain ⟨X, hX, rfl⟩ := hx
      obtain ⟨Y, hY, rfl⟩ := hy
      exact ⟨_, supported_bracket h hB hX hY, projects_bracket h hB hX hY.1 i⟩

include h in
private theorem matched_lie (i j : ι) {e : RationalChange 3}
    (he : Cross.Similarity (F i).Q (F j).Q e)
    (hp : e.l.mulVec '' piece (F i).label (F i).H 1 = piece (F j).label (F j).H 1)
    {X : Mat r} (hx : X ∈ Joint.L hB) : e.l * (P i).l X = (P j).l X * e.l := by
  let D := (F i).polarized
  let E := (F j).polarized
  obtain ⟨v, hv, hn⟩ := Joint.exists_high D (F i).shape
  have hc : (MTQuotient.ofChange e).Compatible 0 (F i).label (F i).H (F j).label (F j).H := by
    intro z _
    change e.l * torusOperator 0 _ _ z = torusOperator 0 _ _ z * e.l
    rw [← he.torus D E (F i).shape (F j).shape hn hv (hp ▸ mem_image_of_mem _ hv),
      RationalChange.act, mul_assoc, e.vl, mul_one]
  let K := ((LinearMap.mulLeft ℂ e.l).comp (P i).l - (LinearMap.mulRight ℂ e.l).comp (P j).l).ker
  have hg : pointGroup 0 a B ⊆ K := by
    intro Y hY
    exact sub_eq_zero.mpr (hc.intertwines_joint_group D.basis E.basis
      ((pair_image h hB i j).1 hY))
  exact sub_eq_zero.mp (lie_subset_submodule hg hx)

private theorem intertwines_conjugates {A D X Y E : Mat 3} (ha : A.det ≠ 0) (hd : D.det ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (he : D * E = c • (E * A)) (hx : E * X = Y * E) :
    E * (A * X * A⁻¹) = (D * Y * D⁻¹) * E := by
  apply ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ha)).mul_right_cancel
  apply smul_right_injective (Mat 3) hc
  calc
    c • (E * (A * X * A⁻¹) * A) = (D * E) * X := by
      simp only [he, smul_mul_assoc, mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), mul_one]
    _ = (D * Y * D⁻¹) * (D * E) := by
      simp only [mul_assoc, hx, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]
    _ = c • ((D * Y * D⁻¹) * E * A) := by rw [he, mul_smul_comm, mul_assoc _ E A]

include h in
/-- The rank-zero components can be linked. Keep them equal to the
components of a single element, while allowing compatible changes
on the rank-one components. -/
theorem Splits.lie_of_components {X Y : Mat r} (hx : X ∈ Joint.L hB)
    (hy : ∀ i, (P i).Respects Y)
    (h₀ : ∀ i, (F i).rank = 0 → (P i).l Y = (P i).l X)
    (h₁ : ∀ i, (F i).rank = 1 → (P i).l Y ∈ Joint.L (F i).polarized)
    (hm : ∀ i j, (F i).rank = 1 → ∀ e : RationalChange 3, Cross.Similarity (F i).Q (F j).Q e →
      e.l.mulVec '' piece (F i).label (F i).H 1 = piece (F j).label (F j).H 1 →
      e.l * (P i).l Y = (P j).l Y * e.l) : Y ∈ Joint.L hB := by
  classical
  let C := Finset.univ.filter (fun i => (F i).rank = 0)
  have ha (S : Finset ι) : ∃ Z ∈ Joint.L hB, ∀ i ∈ S ∪ C, (P i).l Y = (P i).l Z := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.empty_union]
      exact ⟨X, hx, fun i hi => h₀ i (Finset.mem_filter.mp hi).2⟩
    | @insert i S _ ih =>
      obtain ⟨Z, hz, he⟩ := ih
      simp only [Finset.insert_union, Finset.forall_mem_insert]
      by_cases hi : i ∈ C
      · exact ⟨Z, hz, he i (Finset.mem_union_right _ hi), he⟩
      have hr : (F i).rank = 1 := by
        have hb := (F i).bounds
        have hn : (F i).rank ≠ 0 := fun h' => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        omega
      by_cases hj : ∃ j ∈ S ∪ C, (F j).Matches (F i)
      · obtain ⟨j, hj, hk⟩ := hj
        have hr' := hk.rank_eq.trans hr
        obtain ⟨e, hE, hp⟩ := hk
        refine ⟨Z, hz, ?_, he⟩
        have hh := hm j i hr' e hE hp
        rw [he j hj, matched_lie h hB j i hE hp hz] at hh
        simpa only [mul_assoc, e.lv, mul_one] using congrArg (· * e.v) hh.symm
      push Not at hj
      have hZ : (P i).l Z ∈ Joint.L (F i).polarized := by rw [← maps_onto h hB i]; exact ⟨Z, hz, rfl⟩
      obtain ⟨D, hd, hD⟩ := supported_onto h hB i hr (S ∪ C) hj
        ((Joint.L (F i).polarized).sub_mem (h₁ i hr) hZ)
      refine ⟨D + Z, (Joint.L hB).add_mem hd.1 hz, ?_, fun j hj => ?_⟩
      · rw [map_add, hD, sub_add_cancel]
      rw [map_add, hd.2 j hj, zero_add, he j hj]
  obtain ⟨Z, hz, he⟩ := ha Finset.univ
  have hh (i) : (P i).q * Y = (P i).q * Z := by
    rw [hy i, he i (Finset.mem_union_left _ (Finset.mem_univ _)), respects h hB i hz]
  suffices Y = Z by rwa [this]
  calc
    Y = (∑ i, (P i).sectionMap * (P i).q) * Y := by rw [h.total, one_mul]
    _ = (∑ i, (P i).sectionMap * (P i).q) * Z := by simp only [Finset.sum_mul, Matrix.mul_assoc, hh]
    _ = Z := by rw [h.total, one_mul]

include h in
/-- Projective commutation suffices at matched rank-one factors.
At rank zero the action on the Lie algebra is required to be trivial. -/
theorem Splits.normalizes {T : Mat r} (ht : T.det ≠ 0) (ht' : ∀ i, (P i).Respects T)
    (h₁ : ∀ i, (F i).rank = 1 → (P i).l T ∈ normalizer (Joint.L (F i).polarized))
    (h₀ : ∀ i, (F i).rank = 0 → ∀ X ∈ Joint.L (F i).polarized, Commute ((P i).l T) X)
    (hm : ∀ i j, (F i).rank = 1 → ∀ e : RationalChange 3, Cross.Similarity (F i).Q (F j).Q e →
      e.l.mulVec '' piece (F i).label (F i).H 1 = piece (F j).label (F j).H 1 →
      ∃ c : ℂ, c ≠ 0 ∧ (P j).l T * e.l = c • (e.l * (P i).l T)) :
    T ∈ normalizer (Joint.L hB) := by
  refine ⟨ht, fun X hx => ?_⟩
  have hd (i) := (P i).l_det_ne (ht' i) ht
  have hX (i) : (P i).l X ∈ Joint.L (F i).polarized := by rw [← maps_onto h hB i]; exact ⟨X, hx, rfl⟩
  have hTX (i) := (ht' i).mul (respects h hB i hx)
  have he (i) : (P i).l (T * X * T⁻¹) = (P i).l T * (P i).l X * ((P i).l T)⁻¹ := by
    rw [(P i).l_mul (hTX i), (P i).l_mul (ht' i), (P i).l_inv (ht' i) ht]
  refine h.lie_of_components hB hx (fun i => (hTX i).mul ((ht' i).inv ht)) ?_ ?_ ?_
  · intro i hi
    rw [he, (h₀ i hi _ (hX i)).eq, mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd i)), mul_one]
  · intro i hi
    rw [he]
    exact (h₁ i hi).2 _ (hX i)
  intro i j hi e hE hp
  obtain ⟨c, hc, hc'⟩ := hm i j hi e hE hp
  rw [he, he]
  exact intertwines_conjugates (hd i) (hd j) hc hc' (matched_lie h hB i j hE hp hx)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension

/-!
## Comparing the summands in the central marking

The arithmetic patches in the summands may be chosen separately.
The direct sum retains their comparison matrices in the same
rational projections at every specified parameter and conjugate.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Matrix HodgeSum Fuchsian.SpinSquare.Dimension WeightedVariation
noncomputable section

variable {r s n : ℕ}

private theorem section_eq (e : Fin s ↪ Fin r) :
    (MTQuotient.byIndex e).q.transpose = (MTQuotient.byIndex e).sectionMap := by
  ext i j
  change (if e j = i then (1:ℂ) else 0) = if i = e j then 1 else 0
  simp only [eq_comm]

private theorem sections_sum (r s : ℕ) :
    (projLeft r s).sectionMap * (projLeft r s).q +
      (projRight r s).sectionMap * (projRight r s).q = 1 := by
  ext i j
  let f := fun k : Fin (r+s) => (if i = k then (1:ℂ) else 0) * (if k = j then 1 else 0)
  change (∑ k, f (Fin.castAdd s k)) + (∑ k, f (Fin.natAdd r k)) = _
  rw [← Fin.sum_univ_add]
  simp [f, one_apply]

private theorem lifts (U : Mat r) (V : Mat s) :
    (projLeft r s).sectionMap * U = block U V * (projLeft r s).sectionMap ∧
    (projRight r s).sectionMap * V = block U V * (projRight r s).sectionMap := by
  have he : (block U.transpose V.transpose).transpose = block U V := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [transpose_apply, block_ll, block_lr, block_rl, block_rr]
  constructor
  · have h := congrArg Matrix.transpose (project_left U.transpose V.transpose)
    simpa only [transpose_mul, transpose_transpose, he, projLeft, section_eq] using h.symm
  have h := congrArg Matrix.transpose (project_right U.transpose V.transpose)
  simpa only [transpose_mul, transpose_transpose, he, projRight, section_eq] using h.symm

private def projections (P : Fin n → MTQuotient s 3) : Fin (n+1) → MTQuotient (3+s) 3 :=
  Fin.cons (projLeft 3 s) (fun i => (P i).comp (projRight 3 s))

private theorem split_cons {I : Type*} (F : I → Frame) (i : I) {f : Fin n → I}
    {P : Fin n → MTQuotient s 3} {a : Fin s → ℤ} {B : Mat s}
    (h : Splits (F ∘ f) P a B) (hb : B.det ≠ 0) :
    Splits (F ∘ Fin.cons i f) (projections P)
      (Fin.append (F i).label a) (block (F i).H B) := by
  constructor
  · intro j z hz
    rw [torus_block _ _ _ (F i).polarized.basis hb]
    induction j using Fin.cases with
    | zero => exact project_left _ _
    | succ j =>
      simp only [projections, Fin.cons_succ, Function.comp_apply, MTQuotient.comp]
      rw [Matrix.mul_assoc, project_right, ← Matrix.mul_assoc, h.proj j z hz, Matrix.mul_assoc]
      rfl
  · intro j z hz
    rw [torus_block _ _ _ (F i).polarized.basis hb]
    induction j using Fin.cases with
    | zero => exact (lifts _ _).1
    | succ j =>
      have he := h.lift j z hz
      simp only [Function.comp_apply] at he
      simp only [projections, Fin.cons_succ, Function.comp_apply, MTQuotient.comp]
      rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, (lifts _ _).2, Matrix.mul_assoc]
  · rw [Fin.sum_univ_succ]
    simp only [projections, Fin.cons_succ, Fin.cons_zero, MTQuotient.comp]
    have he (j) : ((projRight 3 s).sectionMap * (P j).sectionMap) * ((P j).q * (projRight 3 s).q) =
        (projRight 3 s).sectionMap * ((P j).sectionMap * (P j).q) * (projRight 3 s).q := by
      simp only [Matrix.mul_assoc]
    simp_rw [he]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, h.total, Matrix.mul_one, sections_sum]

private theorem comparison_block (σ : ArithmeticAut) {U A : Mat r} {V B : Mat s}
    (hU : U.det ≠ 0) (hV : V.det ≠ 0) :
    (σ.toRingHom.mapMatrix (block U V))⁻¹ * block A B =
      block ((σ.toRingHom.mapMatrix U)⁻¹ * A) ((σ.toRingHom.mapMatrix V)⁻¹ * B) := by
  have he : σ.toRingHom.mapMatrix (block U V) = block (σ.toRingHom.mapMatrix U) (σ.toRingHom.mapMatrix V) :=
    block_map _ _ _
  have h₁ : (σ.toRingHom.mapMatrix U).det ≠ 0 := by rwa [← RingHom.map_det, map_ne_zero]
  have h₂ : (σ.toRingHom.mapMatrix V).det ≠ 0 := by rwa [← RingHom.map_det, map_ne_zero]
  rw [he, block_inv h₁ h₂, block_mul]

variable {B : ModelObj} {x : B.X} {m : ℕ} {L : B.M.ImmersedPlot (whole B.X) x m}

/-- Choose slots and realize their prescribed comparisons simultaneously. -/
theorem split_patch_list (l : List (WeightedVariation B.M 0))
    (h : ∀ T ∈ l, T.r = 3 ∧ 0 < T.V.data.p (whole B.X))
    {I Z : Type*} (F : I → Frame) (u : Z → Vec m) (A : Z → ArithmeticAut → I → Mat 3)
    (ha : ∀ (V : Variation B.M 3), V.weight = 0 → 0 < V.data.p (whole B.X) →
      ∃ (D : V.ArithmeticPatch L) (i : I), D.i = x ∧ V.label = (F i).label ∧ V.H x x = (F i).H ∧
        ∀ t σ, (σ.toRingHom.mapMatrix (D.c 0))⁻¹ * D.c (u t) = A t σ i) :
    ∃ (E : (sum l).V.ArithmeticPatch L) (n : ℕ) (f : Fin n → I) (P : Fin n → MTQuotient (sum l).r 3),
      E.i = x ∧ Splits (F ∘ f) P (sum l).V.label ((sum l).V.H x x) ∧
      ∀ i t σ, (P i).q * ((σ.toRingHom.mapMatrix (E.c 0))⁻¹ * E.c (u t)) = A t σ (f i) * (P i).q := by
  induction l with
  | nil =>
    obtain ⟨D, hi⟩ := WeightedVariation.exists_patch_sum (k := 0) (L := L) [] (by simp)
    refine ⟨D, 0, Fin.elim0, Fin.elim0, hi, ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩, fun i => i.elim0⟩
    exact @Subsingleton.elim (Mat 0) _ _ _
  | cons U l ih =>
    obtain ⟨r, V, hw⟩ := U
    have hr : r = 3 := (h _ (List.mem_cons_self ..)).1
    subst r
    obtain ⟨D, i, hi, hl, hH, hD⟩ := ha V hw (h _ (List.mem_cons_self ..)).2
    obtain ⟨E, n, f, P, hj, hs, hE⟩ := ih (fun T ht => h T (List.mem_cons_of_mem _ ht))
    let W := (sum l).V
    refine ⟨D.directSum E (hw.trans (sum l).weight.symm) (hi.trans hj.symm),
      n+1, Fin.cons i f, projections P, hi, ?_, ?_⟩
    · change Splits (F ∘ Fin.cons i f) (projections P)
        (Fin.append V.label W.label) (block (V.H x x) (W.H x x))
      rw [hl, hH]
      exact split_cons F i hs (W.polarized x x (W.covers x)).basis
    intro j t σ
    change ((projections P) j).q *
      ((σ.toRingHom.mapMatrix (block (D.c 0) (E.c 0)))⁻¹ * block (D.c (u t)) (E.c (u t))) =
      A t σ ((Fin.cons i f : Fin (n+1) → I) j) * ((projections P) j).q
    rw [comparison_block σ D.invertible E.invertible]
    induction j using Fin.cases with
    | zero => simp only [projections, Fin.cons_zero, project_left, hD]
    | succ j =>
      simp only [projections, Fin.cons_succ, MTQuotient.comp]
      rw [Matrix.mul_assoc, project_right, ← Matrix.mul_assoc, hE, Matrix.mul_assoc]

end
end ZilberPink.Coordinates.FlagJets.Recenter
