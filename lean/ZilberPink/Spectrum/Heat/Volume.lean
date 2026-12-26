import ZilberPink.Spectrum.Adelic.Product
import ZilberPink.Spectrum.GeometricBounds
import ZilberPink.Spectrum.Heat.Sectors
import ZilberPink.Spectrum.Presentations.Rows
import ZilberPink.Spectrum.Volumes.Local
import ZilberPink.ThermalGathering

/-!
# Volume of a product of vertical identity wires

The hub sees each independent label at a distance asymptotic
to the horizontal separation. See §B4 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Heat
open NumberField Adelic Matrix Filter
open scoped Topology
noncomputable section
variable {κ V : Type} [Fintype κ] [DecidableEq κ] [Fintype V]

theorem log_dimension (D : κ → Type) [∀ j, Fintype (D j)] [∀ j, Nonempty (D j)]
    (e : (∀ j, D j) ≃ V) :
    ∑ j, Real.log (Fintype.card (D j)) = Real.log (Fintype.card V) := by
  rw [← Fintype.card_congr e,Fintype.card_pi,Nat.cast_prod,Real.log_prod (by intros; positivity)]

private theorem star_identity [DecidableEq V] (D : κ → Type) [∀ j, Fintype (D j)]
    (e : (∀ j, D j) ≃ V) :
    (Raw.star D).Relabel (Raw.rows D ((1 : Matrix V V ℂ).submatrix id e)) := by
  classical
  refine ⟨Option.rec e (fun _ => Equiv.refl _),fun x => ?_⟩
  let a : ∀ j, D j := x none
  let b : ∀ j, D j := fun j => x (some j)
  change (if ∀ j, a j = b j then (1:ℂ) else 0) = (1 : Matrix V V ℂ) (e a) (e b)
  simp [Matrix.one_apply,funext_iff]

private theorem horizontal_limit (y : ℝ) :
    Tendsto (fun a : ℝ => dist (a:ℂ) (⟨0,y⟩:ℂ) - a) atTop (𝓝 0) := by
  have ht : Tendsto (fun a : ℝ => (y^2/2)/a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    exact sub_nonneg.mpr ((Placement.plane (fun _ : Unit => y)).far a () ha)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
  rw [le_div_iff₀ ha,dist_eq_norm,Complex.norm_def]
  have he : Complex.normSq ((a:ℂ) - (⟨0,y⟩:ℂ)) = a^2 + y^2 := by
    simp [Complex.normSq_apply,pow_two]
  rw [he]
  linarith only [Thermal.extra_distance ha y]

variable [Nonempty κ] [DecidableEq V]
    {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (v : InfinitePlace K) (h : κ → ℝ) (D : κ → Type) [∀ j, Fintype (D j)]
    [∀ j, Nonempty (D j)] (e : (∀ j, D j) ≃ V)

include hd in
theorem identity_volume :
    U.hubVolume ht hw (Placement.plane h) v (Raw.rows D ((1 : Matrix V V ℂ).submatrix id e)) = 0 := by
  let A := Placement.plane h
  let X := Raw.rows D ((1 : Matrix V V ℂ).submatrix id e)
  have he (a : ℝ) : U.hubLog ht hw A v X a =
      ∑ j, (dist (a:ℂ) (⟨0,h j⟩:ℂ) - a)*Real.log (Fintype.card (D j)) := by
    unfold Evaluation.hubLog
    rw [← U.complex_relabel ht hw (A.config a) v (star_identity D e),
      U.complex_star ht hw hd,Real.log_prod (by intros; positivity)]
    change _ - (a+τ/2)*Real.log (Fintype.card V) = _
    rw [← log_dimension D e,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.log_rpow (by positivity)]
    dsimp only [A,Placement.plane]
    ring
  have hu : Tendsto (U.hubLog ht hw A v X) atTop (𝓝 0) := by
    rw [funext he]
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      (horizontal_limit (h j)).mul_const (Real.log (Fintype.card (D j)))
  exact hu.limUnder_eq

end
end ZilberPink.Spectrum.Heat

/-!
## Gathering a wire in a fixed sector

Gather at horizontal distance `S` from the cloud, at the height
of either cloud endpoint. On the cloud side, only the ordinary
letters at the other endpoint incur a cost for vertical motion.
The hub's excess cost vanishes as it recedes. Both cloud
endpoints carry a copy of the sector word.
-/

namespace ZilberPink.Spectrum.Heat
open Tensor
noncomputable section

private theorem plane_dist (a u b v : ℝ) :
    dist (⟨a,u⟩:ℂ) (⟨b,v⟩:ℂ) = Real.sqrt ((a-b)^2+(u-v)^2) := by
  rw [dist_eq_norm,Complex.norm_def,Complex.normSq_apply]
  simp [pow_two]

private theorem quadratic {R : ℝ} (hR : 0 < R) (y : ℝ) :
    Real.sqrt (R^2+y^2) ≤ R + y^2/(2*R) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 2*R),mul_comm]
  exact Thermal.extra_distance hR y

private theorem gathered {a S Y y z p m L Q : ℝ} (hS : 0 < S) (ha : S < a)
    (hy : |y| ≤ Y) (hz : |z| ≤ Y) (hp : 0 ≤ p) (hm : 0 ≤ m) (hL : 0 ≤ L) (hQ : 0 ≤ Q) :
    Real.sqrt ((a-S)^2+z^2)*(p*L) + Real.sqrt (S^2+y^2)*(Q+m*L) + S*(Q+(p-m)*L)
      ≤ ((a+Y^2/(2*(a-S)))*p + m*y^2/(2*S))*L + (2*S+Y)*Q := by
  have hY := (abs_nonneg y).trans hy
  have hs {x : ℝ} (hx : |x| ≤ Y) : x^2 ≤ Y^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hh : Real.sqrt ((a-S)^2+z^2) ≤ a-S + Y^2/(2*(a-S)) := by
    refine (quadratic (sub_pos.mpr ha) z).trans ?_
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (hs hz) (by linarith))
  have hf : Real.sqrt (S^2+y^2) ≤ S+Y := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith,by nlinarith only [hs hy,mul_nonneg hS.le hY]⟩
  rw [mul_add (Real.sqrt (S^2+y^2))]
  refine le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hh (mul_nonneg hp hL))
    (add_le_add (mul_le_mul_of_nonneg_right hf hQ)
      (mul_le_mul_of_nonneg_right (quadratic hS y) (mul_nonneg hm hL)))) le_rfl) ?_
  exact le_of_eq (by ring)

theorem side_card (D : Type) [Fintype D] (p k : ℕ) (b : Bool) :
    Fintype.card (Side D p k b) = p.choose k * Fintype.card D ^ (if b then k else p-k) := by
  have he (w : Word p k) : (places w b).card = if b then k else p-k := by
    cases b <;> simp [places,Finset.card_compl,w.property]
  simp only [Side,Fintype.card_sigma,Fintype.card_fun,Fintype.card_coe,he,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,word_card,Nat.cast_id]

variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ} (F : ModularFamily K W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ) (o j : κ) (ho : h o = 0)
    (D : Type) [Fintype D] [Nonempty D] (p k : ℕ) (hk : k ≤ p)

local notation "L" => Real.log (Fintype.card D)
local notation "Q" => Real.log (p.choose k)

include hw hd hk in
private theorem single_transport (a S z : ℝ) :
    F.prices ((Placement.plane h).config a) (ofRaw (Raw.merge (port o j) (single K D p k))) ≤
      Real.sqrt ((a-S)^2+z^2)*((p:ℝ)*L) +
      (Real.sqrt (S^2+(h j-z)^2)*(Q+(k:ℝ)*L) + Real.sqrt (S^2+(h o-z)^2)*(Q+((p:ℝ)-k)*L)) := by
  let A := single K D p k
  let f := (Placement.plane h).site a ∘ port o j
  have he : F.prices (Config.of f) (ofRaw A) =
      F.prices ((Placement.plane h).config a) (ofRaw (Raw.merge (port o j) A)) :=
    F.compatible (Config.of f) ((Placement.plane h).config a) (port o j) rfl (ofRaw A)
  have hb := F.transport hw A f (fun _ => (⟨S,z⟩:ℂ))
  rw [F.coincident hd,sub_zero,he] at hb
  simp only [hd,Fintype.sum_option,Fintype.sum_bool] at hb
  refine (le_of_abs_le hb).trans_eq ?_
  change dist (⟨a,0⟩:ℂ) ⟨S,z⟩ * Real.log (Fintype.card (Fin p → D)) +
    (dist (⟨0,h j⟩:ℂ) ⟨S,z⟩ * Real.log (Fintype.card (Side D p k true)) +
     dist (⟨0,h o⟩:ℂ) ⟨S,z⟩ * Real.log (Fintype.card (Side D p k false))) = _
  have hh (n : ℕ) : Real.log (↑(p.choose k * Fintype.card D ^ n):ℝ) = Q + (n:ℝ)*L := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')),Real.log_pow]
  simp only [plane_dist,zero_sub,neg_sq,side_card,Bool.false_eq_true,↓reduceIte,hh,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,Nat.cast_sub hk]

include hw hd ho hk in
/-- If the hub lies beyond the signal, the cost of its vertical
displacement tends to zero as the hub goes to infinity. -/
theorem single_bound (b : Bool) {a S Y : ℝ} (hS : 0 < S) (ha : S < a) (hj : |h j| ≤ Y) :
    F.prices ((Placement.plane h).config a) (ofRaw (Raw.merge (port o j) (single K D p k))) ≤
      ((a+Y^2/(2*(a-S)))*(p:ℝ) + (if b then (p:ℝ)-(k:ℝ) else k)*(h j)^2/(2*S))*L + (2*S+Y)*Q := by
  have hb := single_transport F hw hd h o j D p k hk a S
  have hL := Real.log_natCast_nonneg (Fintype.card D)
  have hQ := Real.log_natCast_nonneg (p.choose k)
  cases b
  · have hz : |(0:ℝ)| ≤ Y := by simpa using (abs_nonneg (h j)).trans hj
    have hg := gathered hS ha hj hz (Nat.cast_nonneg (α:=ℝ) p) (Nat.cast_nonneg (α:=ℝ) k) hL hQ
    refine (hb 0).trans (le_trans ?_ hg)
    simp only [ho,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq hS.le,add_assoc,le_refl]
  have hm : 0 ≤ (p:ℝ)-k := sub_nonneg.mpr (Nat.cast_le.mpr hk)
  have hg := gathered hS ha hj hj (Nat.cast_nonneg (α:=ℝ) p) hm hL hQ
  refine (hb (h j)).trans (le_trans ?_ hg)
  simp only [ho,zero_sub,neg_sq,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq hS.le]
  exact le_of_eq (by ring)

end
end ZilberPink.Spectrum.Heat

/-!
## Two choices in each copy

The number of sectors costs nothing per copy at a fixed hub.
Multiplicity within one sector is charged at its own rate.
-/

namespace ZilberPink.Spectrum.Heat
open Filter NumberField Adelic
open scoped Topology
noncomputable section

private theorem binomial_term {p k : ℕ} (hk : k ≤ p) (x : ℝ) :
    Real.log (p.choose k) + k*x ≤ p*Real.log (1 + Real.exp x) := by
  have hi : Real.exp x ^ k * (p.choose k : ℝ) ≤ (Real.exp x + 1)^p := by
    rw [add_pow]
    simp only [one_pow,mul_one]
    exact Finset.single_le_sum (f:=fun i => Real.exp x ^ i * (p.choose i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hc : 0 < (p.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have h := Real.log_le_log (by positivity) hi
  rw [Real.log_mul (by positivity) hc.ne',Real.log_pow,Real.log_exp,Real.log_pow] at h
  simpa only [add_comm] using h

theorem binomial_bound {p k : ℕ} (hk : k ≤ p) (b : Bool) (s : ℝ) {A : ℝ} (hA : 0 < A) :
    A * Real.log (p.choose k) + (if b then (p:ℝ)-k else k)*s ≤
      p * (A*Real.log (1 + Real.exp (s/A))) := by
  have hi : Real.log (p.choose k) + (if b then (p:ℝ)-k else k)*(s/A) ≤
      p*Real.log (1 + Real.exp (s/A)) := by
    cases b
    · exact binomial_term hk _
    simpa only [↓reduceIte,Nat.cast_sub hk,Nat.choose_symm hk] using
      binomial_term (Nat.sub_le p k) (s/A)
  have hh := mul_le_mul_of_nonneg_left hi hA.le
  rw [mul_add,mul_left_comm A _ (s/A),mul_div_cancel₀ _ hA.ne',mul_left_comm A (p:ℝ)] at hh
  exact hh

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (C : Config ℂ) (v : InfinitePlace K) (X : Raw C.leg ℂ)

open private Evaluation.completed Evaluation.positive_width from ZilberPink.Spectrum.Adelic.Completion in
/-- Remove the polynomial sector count before sending the hub to infinity. -/
theorem powers_bound (hx : X.val ≠ 0) {L : ℝ}
    (Y : ∀ p, Fin (p+1) → (X.power p).Index → ℂ)
    (he : ∀ p, (X.power p).val = ∑ k, Y p k)
    (hb : ∀ p k, Real.log (U.complexPrice ht hw C v ((X.power p).replace (Y p k))) ≤ p*L) :
    Real.log (U.complexPrice ht hw C v X) ≤ L := by
  let w := sumWidth W τ C
  have hh : 0 < w := Evaluation.positive_width ht hw C
  let P := Evaluation.completed U ht hw C v
  have hp := P.pos hx
  have hu : Tendsto (fun p : ℕ => L + w*Real.log (p+1)/(p:ℝ)) atTop (𝓝 L) := by
    simpa using (Thermal.log_sector_cost w).const_add L
  apply ge_of_tendsto hu
  filter_upwards [eventually_gt_atTop 0] with p hn
  let Z (k : Fin (p+1)) := (X.power p).replace (Y p k)
  have hv : ∑ _ : Fin (p+1), P.val X ^ p / ((p:ℝ)+1) ≤ ∑ k, P.val (Z k) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
      mul_div_cancel₀ _ (by positivity),← P.power]
    have h := P.sum (div_pos ht hh) Finset.univ (X.power p) (Y p)
    rwa [← he] at h
  obtain ⟨k,_,hk⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hv
  have hf : 0 < P.val X ^ p / ((p:ℝ)+1) := by positivity
  have hl := Real.log_le_log hf hk
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow] at hl
  have hk' := hb p k
  change Real.log (P.val (Z k) ^ w) ≤ _ at hk'
  rw [Real.log_rpow (hf.trans_le hk)] at hk'
  change Real.log (P.val X ^ w) ≤ _
  rw [Real.log_rpow hp,← sub_le_iff_le_add',le_div_iff₀ (Nat.cast_pos.mpr hn)]
  linarith only [mul_le_mul_of_nonneg_left hl hh.le,hk']

end
end ZilberPink.Spectrum.Heat

/-!
## Upper bounds for both directed volumes of a product

Gather the independent wires in each sector before summing over
the number of switches. At a fixed hub the sum costs a polynomial
factor in the power. Pass to large powers first, then send the
hub to infinity.
-/

namespace ZilberPink.Spectrum.Heat
open NumberField Adelic Matrix Filter Tensor
open scoped Topology
noncomputable section
variable {κ V : Type} [Fintype κ]

def rate (τ : ℝ) (h : κ → ℝ) (S : ℝ) := τ/2 + ∑ j, (2*S + |h j|)

def energy (h : κ → ℝ) (E : κ → Type) [∀ j, Fintype (E j)] :=
  ∑ j, (h j)^2 * Real.log (Fintype.card (E j))

theorem rate_pos {τ : ℝ} (ht : 0 < τ) (h : κ → ℝ) {S : ℝ} (hs : 0 < S) :
    0 < rate τ h S := by unfold rate; positivity

variable [DecidableEq κ] [Fintype V] [DecidableEq V]
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (u : (∀ j, D j) ≃ V) (e : (∀ j, E j) ≃ V)

def shiftedSwitch (b : Bool) (τ t : ℝ) : Raw (Option κ) ℂ :=
  switch D E u e (if b then (Real.exp (-t/τ):ℂ) else 1) (if b then 1 else (Real.exp (-t/τ):ℂ))

variable [Nonempty κ] [Nonempty V]

private theorem switch_full (x y : ℂ) (hx : x ≠ 0) :
    (switch D E u e x y).val ≠ 0 ∧ (switch D E u e x y).hubRank = Fintype.card V := by
  let T := Raw.tagRows D E (x • (1 : Matrix V V ℂ).submatrix id u)
    (y • (1 : Matrix V V ℂ).submatrix id e)
  let f (i : V) (j : κ) : D j ⊕ E j := .inl (u.symm i j)
  have he : T.submatrix id f = x • 1 := by
    ext i k
    simp only [T,f,submatrix_apply,id_eq,Raw.tagRows_inl,Matrix.smul_apply]
    exact congrArg (fun l => x • (1 : Matrix V V ℂ) i l) (u.apply_symm_apply k)
  have hr : T.rank = Fintype.card V := by
    refine le_antisymm T.rank_le_card_height ?_
    have hl := T.rank_submatrix_le id f
    have hn : (x • (1 : Matrix V V ℂ)).det ≠ 0 := by simp [hx]
    rwa [he,Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))] at hl
  exact ⟨Raw.rows_ne_of_rank _ _ hr,(Raw.rows_hubRank _ _).trans hr⟩

end
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (v : InfinitePlace K)
    {κ V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype V] [Nonempty V]
    (h : κ → ℝ) (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (u : (∀ j, D j) ≃ V) (e : (∀ j, E j) ≃ V) (o : κ) (ho : h o = 0)
local notation "d" => (Fintype.card V : ℝ)

open private log_mul_le from ZilberPink.Spectrum.Transport in
omit [Scaling K] [IsTotallyComplex K] [DecidableEq κ] [Nonempty κ] in
private theorem price_le_sum (C : Config ℂ) (hc : 0 ≤ W C) (X : Tensor C.leg K)
    (Y : κ → Tensor C.leg K) (hxy : X ≤ ∏ j, Y j) :
    F.prices C X ≤ ∑ j, F.prices C (Y j) := by
  classical
  let f := F.eval C
  have hf : MonotoneMap (· ≤ ·) f := fun _ _ h => F.mono C _ _ (blocked_of_le h)
  have hp (s : Finset κ) : Real.log (f (∏ j ∈ s, Y j)) ≤ ∑ j ∈ s, Real.log (f (Y j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      exact (log_mul_le f hf _ _).trans (add_le_add le_rfl ih)
  exact (mul_le_mul_of_nonneg_left ((log_mono f hf hxy).trans (hp _)) hc).trans_eq (Finset.mul_sum ..)

include hw hd ho in
omit [Scaling K] [IsTotallyComplex K] in
private theorem geometric_bound (p k : ℕ) (hk : k ≤ p) (b : Bool) {a S : ℝ} (hS : 0 < S) (ha : S < a)
    (hD : ∀ j, j ≠ o → Subsingleton (D j)) :
    F.prices ((Placement.plane h).config a) (ofRaw (sector K D E u e p k)) ≤
      p * (a*Real.log d + energy h E / (2*(a-S))) +
      (if b then (p:ℝ)-k else k) * (energy h E / (2*S)) +
      (∑ j, (2*S+|h j|)) * Real.log (p.choose k) := by
  haveI (j : κ) : Nonempty (E j) := ⟨e.symm (Classical.arbitrary V) j⟩
  have he := Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
    single_bound F hw hd h o j ho (E j) p k hk b hS ha le_rfl
  refine (price_le_sum _ (hw _) _ _ (sector_le K D E u e p k o hD)).trans (he.trans_eq ?_)
  rw [← log_dimension E e]
  simp only [energy,Finset.mul_sum,Finset.sum_div,Finset.sum_mul,← Finset.sum_add_distrib,sq_abs]
  exact Finset.sum_congr rfl fun j _ => by ring

include hd ho in
private theorem local_bound (p k : ℕ) (hk : k ≤ p) (b : Bool) {a S : ℝ} (hS : 0 < S) (ha : S < a)
    (hD : ∀ j, j ≠ o → Subsingleton (D j)) :
    Real.log (U.complexPrice ht hw ((Placement.plane h).config a) v (sector ℂ D E u e p k)) ≤
      p*((a+τ/2)*Real.log d + energy h E/(2*(a-S))) +
      (if b then (p:ℝ)-k else k) * (energy h E/(2*S)) + rate τ h S * Real.log (p.choose k) := by
  let X : Regular (Option κ) K := ⟨_,Function.ne_iff.mp (sector_ne K D E u e p k hk)⟩
  let C := (Placement.plane h).config a
  have hn : (Scaled.placesNorm (.inl v)).norm X.val =
      Real.sqrt ((p.choose k:ℝ)*d^p) := by
    rw [← sector_sq D E u e,← sector_map K D E u e _ _ v.embedding]
    rfl
  rw [← sector_map K D E u e _ _ v.embedding,U.complex_map]
  have hp : 0 < (p.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hh := log_price_le F τ C X (.inl v) U
  rw [hn,Real.log_sqrt (by positivity),Real.log_mul hp.ne' (by positivity),Real.log_pow] at hh
  have hu := geometric_bound (F:=F) hw hd h D E u e o ho p k hk b hS ha hD
  refine hh.trans ((add_le_add_left hu _).trans_eq ?_)
  unfold rate
  ring

variable [DecidableEq V] (hD : ∀ j, j ≠ o → Subsingleton (D j))
    (b : Bool) (S : ℝ) (hS : 0 < S) (t : ℝ)
local notation "X" => shiftedSwitch D E u e b τ t
local notation "L" => rate τ h S * Real.log (1 + Real.exp ((energy h E / (2*S) - t) / rate τ h S))

include hd ho hD hS in
theorem switch_bound :
    U.hubVolume ht hw (Placement.plane h) v X ≤ L := by
  let A := Placement.plane h
  let c : ℂ := Real.exp (-t/τ)
  have hc : c ≠ 0 := by simp [c]
  obtain ⟨hx,hr⟩ := switch_full D E u e (if b then c else 1) (if b then 1 else c)
    (by split <;> simp [hc])
  have hh := U.fullRank_limit ht hw hd h v X hx hr
  have hl : Tendsto (fun a : ℝ => energy h E / (2*(a-S)) + L) atTop (𝓝 L) := by
    have hu : Tendsto (fun a : ℝ => 2*(a-S)) atTop atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -S))).const_mul_atTop (by norm_num : (0:ℝ)<2)
    simpa using ((tendsto_const_nhds (x:=energy h E)).div_atTop hu).add_const (L)
  refine le_of_tendsto_of_tendsto hh hl ?_
  filter_upwards [eventually_gt_atTop S] with a ha
  unfold Evaluation.hubLog
  rw [sub_le_iff_le_add']
  let Y (p : ℕ) (k : Fin (p+1)) (x : ((X).power p).Index) :=
    c^(if b then p-k.val else k.val) * (sector ℂ D E u e p k).val x
  refine powers_bound U ht hw (A.config a) v X hx Y ?_ ?_
  · intro p
    funext x
    rw [Finset.sum_apply]
    unfold shiftedSwitch
    rw [switch_power]
    cases b <;> simp only [Y,Bool.false_eq_true,↓reduceIte,one_pow,one_mul,mul_one,c]
  intro p k
  have hk := Nat.le_of_lt_succ k.isLt
  let m := if b then p-k.val else k.val
  let T := sector ℂ D E u e p k
  have hm : (m:ℝ) = (if b then (p:ℝ)-k.val else k.val) := by
    cases b <;> simp [m,Nat.cast_sub hk]
  have hpos := U.complex_pos ht hw (A.config a) v (sector_ne ℂ D E u e p k hk)
  change Real.log (U.complexPrice ht hw (A.config a) v (T.replace (fun x => c^m*T.val x))) ≤
    (p:ℝ)*((a+τ/2)*Real.log d + (energy h E/(2*(a-S)) + L))
  have hn : 0 < ‖c^m‖ := norm_pos_iff.mpr (pow_ne_zero _ hc)
  have hnorm : ‖c‖ = Real.exp (-t/τ) := by
    simp only [c,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  rw [U.complex_scale,Real.log_mul (by positivity) hpos.ne',Real.log_rpow (by positivity),
    norm_pow,Real.log_pow,hnorm,Real.log_exp,
    show τ*((m:ℝ)*(-t/τ)) = -(m:ℝ)*t by field_simp,hm]
  have h₁ := local_bound U ht hw hd v h D E u e o ho p k hk b hS ha hD
  have h₂ := binomial_bound hk b (energy h E/(2*S)-t) (rate_pos ht h hS)
  linarith only [h₁,h₂]

end
end ZilberPink.Spectrum.Heat
