import ZilberPink.Spectrum.Volumes.Local

/-!
# Prices of synchronized and independent labels

The star is a product of two-point labels up to bijections
of the local alphabets. Thus every wire contributes the
two-point width and the archimedean term.
-/

namespace ZilberPink.Spectrum
open private Raw.spoke Raw.spoke_entry from ZilberPink.Spectrum.Star
open NumberField
noncomputable section

namespace Raw
variable {κ : Type} [Fintype κ] [DecidableEq κ] (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

private theorem stack_spokes :
    (Parity.stack (fun i => Raw.spoke i (Fintype.card (D i))) : Raw _ ℂ).Relabel (star D) := by
  classical
  let T : Raw _ ℂ := Parity.stack (fun i => Raw.spoke i (Fintype.card (D i)))
  let e i := (Fintype.equivFin (D i)).symm
  let hub (x : T.site none) i := e i (x i ⟨false,rfl⟩)
  let leaf i (x : T.site (some i)) := e i (x i ⟨true,rfl⟩)
  have hhub : Function.Bijective hub := by
    constructor
    · intro x y h
      funext j ⟨b,hb⟩
      cases b with
      | false => exact (e j).injective (congrFun h j)
      | true => cases hb
    intro u
    exact ⟨fun i _ => (e i).symm (u i),funext fun i => (e i).apply_symm_apply _⟩
  have hleaf i : Function.Bijective (leaf i) := by
    constructor
    · intro x y h
      funext j ⟨b,hb⟩
      cases b with
      | false => cases hb
      | true =>
        have hj : j = i := Option.some.inj hb
        subst j
        exact (e i).injective h
    intro u
    let z := Function.update (fun j => Classical.arbitrary (D j)) i u
    refine ⟨fun j _ => (e j).symm (z j),?_⟩
    exact ((e i).apply_symm_apply _).trans (Function.update_self ..)
  let f : ∀ i, T.site i ≃ (star (K:=ℂ) D).site i :=
    Option.rec (Equiv.ofBijective hub hhub) fun i => Equiv.ofBijective (leaf i) (hleaf i)
  refine ⟨f,fun x => ?_⟩
  change (∏ i, (Raw.spoke i (Fintype.card (D i)) : Raw _ ℂ).val (fun j => x j i)) =
    if ∀ i, hub (x none) i = leaf i (x (some i)) then 1 else 0
  simp only [Raw.spoke_entry,hub,leaf,Equiv.apply_eq_iff_eq,Fintype.prod_boole]
  exact if_congr Iff.rfl rfl rfl

end Raw

namespace Adelic.Evaluation
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
section
variable (C : Config ℂ) (v : InfinitePlace K)

theorem complex_diagonal (d : ℕ) (hd : 0 < d) :
    U.complexPrice ht hw C v (.diagonal d) = (d:ℝ)^(W C + τ/2) := by
  let S := (Finset.univ : Finset C.leg)
  haveI : Nonempty ↥S := ⟨⟨Classical.arbitrary _,Finset.mem_univ _⟩⟩
  let x := fun i : Bool × ↥S => C.point i.2
  have he : W (Config.of x) = W C := le_antisymm
    (F.width_le_of_range hw x C.point (fun i => ⟨i.2,rfl⟩))
    (F.width_le_of_range hw C.point x (fun i => ⟨(false,⟨i,Finset.mem_univ _⟩),rfl⟩))
  rw [← U.complex_relabel ht hw C v (Local.label_univ d),U.complex_label ht hw C v S d hd]
  exact congrArg (fun w : ℝ => (d:ℝ)^(w+τ/2)) he

private theorem complex_stack_fin {n : ℕ} (X : Fin n → Raw C.leg ℂ) :
    U.complexPrice ht hw C v (Parity.stack X) = ∏ i, U.complexPrice ht hw C v (X i) := by
  induction n with
  | zero =>
    have he : (Parity.stack X).Relabel .one :=
      ⟨fun i => Equiv.ofUnique (∀ j, (X j).site i) Unit,fun _ => by simp [Parity.stack,Raw.one]⟩
    rw [U.complex_relabel ht hw C v he,U.complex_one,Fin.prod_univ_zero]
  | succ n ih =>
    have he : (Parity.stack X).Relabel ((X 0).times (Parity.stack fun j : Fin n => X j.succ)) :=
      ⟨fun i => (Fin.consEquiv (fun j => (X j).site i)).symm,fun _ => Fin.prod_univ_succ _⟩
    rw [U.complex_relabel ht hw C v he,U.complex_times,ih,Fin.prod_univ_succ]

theorem complex_stack {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → Raw C.leg ℂ) :
    U.complexPrice ht hw C v (Parity.stack X) = ∏ i, U.complexPrice ht hw C v (X i) := by
  let e := (Fintype.equivFin ι).symm
  rw [U.complex_relabel ht hw C v (Parity.stack_reindex e X),complex_stack_fin]
  exact e.prod_comp (fun i => U.complexPrice ht hw C v (X i))
end

variable (hd : ∀ x y, W (Config.pair x y) = dist x y)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (A : Placement κ ℂ) (a : ℝ) (v : InfinitePlace K)
include hd

theorem complex_star :
    U.complexPrice ht hw (A.config a) v (Raw.star D) =
      ∏ i, (Fintype.card (D i):ℝ)^(dist (A.hub a) (A.cloud i) + τ/2) := by
  rw [← U.complex_relabel ht hw (A.config a) v (Raw.stack_spokes D),complex_stack]
  refine Finset.prod_congr rfl fun i _ => ?_
  let C := Config.pair (A.hub a) (A.cloud i)
  let f : C.leg → (A.config a).leg := fun b => if b then some i else none
  have hf : C.point = (A.config a).point ∘ f := funext fun b => by cases b <;> rfl
  rw [show Raw.spoke i (Fintype.card (D i)) = Raw.merge f (Raw.diagonal (Fintype.card (D i)) : Raw _ ℂ) from rfl,
    ← U.complex_place ht hw (A.config a) v f hf, complex_diagonal _ _ _ _ _ _ Fintype.card_pos]
  exact congrArg (fun x : ℝ => (Fintype.card (D i):ℝ)^(x+τ/2)) (hd _ _)

theorem star_price (ha : 0 < a) (m : ℕ) (hm : 0 < m) :
    (a+τ/2) * (Real.log m + ∑ i, Real.log (Fintype.card (D i))) ≤
      Real.log (U.complexPrice ht hw (A.config a) v ((Raw.diagonal m).times (Raw.star D))) := by
  have hp (i : κ) : 0 < (Fintype.card (D i):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr (i : κ) := Real.rpow_pos_of_pos (hp i) (dist (A.hub a) (A.cloud i)+τ/2)
  have hn : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  rw [complex_times,U.complex_diagonal ht hw _ v m hm,U.complex_star ht hw hd,
    Real.log_mul (Real.rpow_pos_of_pos hn _).ne' (Finset.prod_pos (fun i _ => hr i)).ne',
    Real.log_rpow hn,Real.log_prod (fun i _ => (hr i).ne'),mul_add,Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (add_le_add_left (A.width_lower F hw hd a ha) _)
    (Real.log_natCast_nonneg m)) (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.log_rpow (hp i)]
  exact mul_le_mul_of_nonneg_right (add_le_add_left (A.far a i ha) _) (Real.log_natCast_nonneg _)

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Coordinate projections for complex prices

Selecting entries along an injection at each site has operator
norm at most one.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Operator
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
  {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
  (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (C : Config ℂ) (v : InfinitePlace K)

theorem complex_select (X Y : Raw C.leg ℂ) (p : ∀ i, X.site i ↪ Y.site i)
    (h : ∀ x, X.val x = Y.val (fun i => p i (x i))) :
    U.complexPrice ht hw C v X ≤ U.complexPrice ht hw C v Y := by
  classical
  let M (i) (x : X.site i) (y : Y.site i) : ℂ := if y = p i x then 1 else 0
  have he (x) : X.val x = ∑ y, (∏ i, M i (x i) (y i)) * Y.val y :=
    (h x).trans (Y.eval_delta _).symm
  have hb (i) : ComplexBound (M i) 1 := by
    intro u
    have hm (x) : act (M i) u x = u (p i x) := by
      change (∑ y, (if y = p i x then 1 else 0) * u y) = _
      simp
    have hl : ∑ y ∈ Finset.univ.map (p i), ‖u y‖^2 ≤ ∑ y, ‖u y‖^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    simpa only [hm, one_pow, one_mul, Finset.sum_map] using hl
  simpa using U.complex_operators ht hw C v Y X M he (fun _ => 1) (fun _ => zero_le_one) hb

end
end ZilberPink.Spectrum.Adelic.Evaluation

namespace ZilberPink.Thermal.Matrices.Pivots
variable {q d l : ℕ} {T : Mat q d l}

/-- Applying a field automorphism preserves the pivot labels. -/
def map (P : Pivots T) (σ : ℂ ≃+* ℂ) : Pivots (T.map σ) where
  row := P.row
  dim := P.dim
  label := P.label
  entry i j := by
    change σ (T i (P.label j.1, j.2)) = _
    rw [P.entry, Matrix.one_apply, apply_ite σ, map_one, map_zero]

end ZilberPink.Thermal.Matrices.Pivots

/-!
## Moving the hub of a matrix

Only the row index moves. Its dimension at power `p` is
`(q*d)^p`. Hence the local price of any matrix, including
the scored one, increases by at most the hub displacement
times the logarithm of this dimension.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Thermal Thermal.Matrices
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
  {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
  (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {q d l p : ℕ}
  (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
  (A : Placement κ ℂ) (v : InfinitePlace K)
  {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)

include hd ha hab

private theorem complex_hub (B : Raw (Option κ) ℂ) :
    Real.log (U.complexPrice ht hw (A.config b) v B) ≤
      Real.log (U.complexPrice ht hw (A.config a) v B) +
        (b-a) * Real.log (Fintype.card (B.site none)) := by
  have hn := Real.log_natCast_nonneg (Fintype.card (B.site none))
  by_cases hz : B.val = 0
  · rw [(U.complex_zero ht hw (A.config a) v B).mpr hz,
      (U.complex_zero ht hw (A.config b) v B).mpr hz]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab) hn)
  have h := U.complex_move ht hw v hd (A.site a) (A.site b) B
  have hl := Real.log_le_log (U.complex_pos ht hw (A.config b) v hz) h
  rw [Real.log_mul (U.complex_pos ht hw (A.config a) v hz).ne' (Real.exp_ne_zero _),
    Real.log_exp] at hl
  simp only [Fintype.sum_option, Placement.site, dist_self, zero_mul, Finset.sum_const_zero, add_zero] at hl
  rw [dist_comm] at hl
  exact hl.trans (add_le_add_right (mul_le_mul_of_nonneg_right (A.move a b ha hab) hn) _)

theorem matrixPrice_hub (hq : 0 < q) (hD : 0 < d) (B : MatPower q d l p) :
    (U.matrixPrice ht hw D e A b v).value p B ≤
      (U.matrixPrice ht hw D e A a v).value p B + (b-a)*(Real.log d + Real.log q)*p := by
  rw [matrixPrice_value, matrixPrice_value]
  have h := U.complex_hub ht hw hd A v ha hab (Raw.box D e B)
  change _ ≤ _ + (b-a)*Real.log (Fintype.card (Fin p → Matrices.Index q d)) at h
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_mul, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.mpr hq.ne')
      (Nat.cast_ne_zero.mpr hD.ne')] at h
  exact h.trans_eq (by ring)

theorem scored_hub (hq : 0 < q) (hD : 0 < d) (T : Mat q d l) (s : Fin l → ℝ) :
    (U.matrixPrice ht hw D e A b v).scoredValue T s ≤
      (U.matrixPrice ht hw D e A a v).scoredValue T s + (b-a)*(Real.log d + Real.log q) := by
  simpa only [LocalPrice.scoredValue, Nat.cast_one, mul_one] using
    U.matrixPrice_hub ht hw hd D e A v ha hab hq hD (Thermal.power (scored T s τ) 1)

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Local pivot lower bound

Selecting pivot rows and flags by count leaves a synchronized
label for the pivot words and independent wires for the ordinary
column indices. The selection has operator norm at most one.
The estimate holds at each infinite place before averaging.
See §H9b of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, and Appendix A.1 of the manuscript.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Thermal Thermal.Matrices
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
  {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
  (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
  {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {q d l p : ℕ}
  (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (e : (∀ i, D i) ≃ Fin d)
  (A : Placement κ ℂ) (v : InfinitePlace K) {a : ℝ} (ha : 0 < a)
  {T : Mat q d l} (P : Pivots T) (hp : 0 < p) (w : Word p q)

include hd ha hp

theorem matrixPrice_pivot_sharp :
    (a+τ/2) * (Real.log d + Real.log (multiplicity (count w))/p) ≤
      (U.matrixPrice ht hw D e A a v).value p (sector T (count (P.label ∘ w)))/p := by
  let c := count (P.label ∘ w)
  let m := Thermal.multiplicity (count w)
  have hm : 0 < m := Finset.card_pos.mpr ⟨w, by simp⟩
  let D' := fun i => Fin p → D i
  let X : Raw (Option κ) ℂ := (Raw.diagonal m).times (Raw.star D')
  have hpos : 0 < U.complexPrice ht hw (A.config a) v X := by
    rw [show X = (Raw.diagonal m).times (Raw.star D') from rfl, complex_times,
      U.complex_diagonal ht hw _ v m hm, U.complex_star ht hw hd]
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm) _) (Finset.prod_pos fun _ _ =>
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  have he : Raw.box D e (sector T c) = Raw.cloud D e T c := Raw.box_sector D e T (RingHom.id ℂ) c
  obtain ⟨b,hb⟩ := Raw.cloud_pivot_embedding D e T (RingHom.id ℂ) P w
  have hl := Real.log_le_log hpos (U.complex_select ht hw (A.config a) v X (Raw.cloud D e T c) b hb)
  have h := U.star_price ht hw hd (fun i => Fin p → D i) A a v ha m hm
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    ← Finset.mul_sum, cloud_log_dim D e] at h
  rw [matrixPrice_value, he, le_div_iff₀ (Nat.cast_pos.mpr hp)]
  refine le_trans ?_ (h.trans hl)
  rw [mul_assoc, add_mul (Real.log d), div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  exact le_of_eq (by dsimp only [m]; ring)

theorem matrixPrice_pivot :
    a * (Real.log d + Real.log (multiplicity (count w))/p) ≤
      (U.matrixPrice ht hw D e A a v).value p (sector T (count (P.label ∘ w)))/p := by
  refine le_trans ?_ (U.matrixPrice_pivot_sharp ht hw hd D e A v ha P hp w)
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (add_nonneg (Real.log_natCast_nonneg d) (div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)))

end
end ZilberPink.Spectrum.Adelic.Evaluation
