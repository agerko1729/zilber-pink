import ZilberPink.Spectrum.Products.Transfer

/-!
# Price at the two hubs

A dummy label allows a tensor at either hub to occupy the same
configuration as a direct wire between the hubs. See §B4 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open NumberField
noncomputable section

namespace Complement
variable {κ I J : Type} [Fintype I] [Fintype J] {D E : κ → Type}
    [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

def front (A : Matrix I (∀ j, D j) ℂ) :=
  box D (fun i (_ : Unit) x => A i x)

private def back (A : Matrix I (∀ j, D j) ℂ) :=
  box D (fun (_ : Unit) i x => A i x)

def spread (A : Matrix I (∀ j, D j) ℂ) (B : Matrix J (∀ j, E j) ℂ) :=
  box (fun j => D j × E j) (fun i k x => A i (fun j => (x j).1) * B k (fun j => (x j).2))

def bridge (κ I : Type) [Fintype I] [DecidableEq I] :=
  box (fun _ : κ => Unit) (fun i j _ => (1 : Matrix I I ℂ) i j)

theorem front_ne {A : Matrix I (∀ j, D j) ℂ} (hA : A ≠ 0) : (front A).val ≠ 0 := by
  intro hz
  apply hA
  ext i x
  exact congrFun hz (pack i () x)

theorem spread_ne {A : Matrix I (∀ j, D j) ℂ} {B : Matrix J (∀ j, E j) ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) : (spread A B).val ≠ 0 := by
  obtain ⟨i,x,hx⟩ : ∃ i x, A i x ≠ 0 := by
    by_contra! hz
    exact hA (Matrix.ext hz)
  intro hz
  apply hB
  ext k y
  exact (mul_eq_zero.mp (congrFun hz (pack i k (fun j => (x j,y j))))).resolve_left hx

theorem bridge_ne (κ I : Type) [Fintype I] [DecidableEq I] [Nonempty I] : (bridge κ I).val ≠ 0 := by
  intro hz
  let i := Classical.arbitrary I
  have hx : (1 : Matrix I I ℂ) i i = 0 := congrFun hz (pack i i (fun _ => ()))
  simp at hx

private theorem spread_relabel (A : Matrix I (∀ j, D j) ℂ) (B : Matrix J (∀ j, E j) ℂ) :
    ((front A).times (back B)).Relabel (spread A B) :=
  ⟨Option.rec (Equiv.prodUnique I Unit)
    (Option.rec ((Equiv.prodComm Unit J).trans (Equiv.prodUnique J Unit))
      (fun j => Equiv.refl (D j × E j))), fun _ => rfl⟩

/-- Add singleton alphabets at unused sites of an injection. -/
private theorem dummy {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (A : Raw α ℂ) (B : Raw β ℂ)
    (e : ∀ i, B.site (f i) ≃ A.site i) (hu : ∀ j, j ∉ Set.range f → B.site j = Unit)
    (hv : ∀ x, B.val x = A.val (fun i => e i (x (f i)))) :
    B.Relabel (Raw.merge f A) := by
  let g (j : β) (x : B.site j) (i : {i // f i = j}) := e i.val (i.property.symm ▸ x)
  have hg (j : β) : Function.Bijective (g j) := by
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      refine ⟨fun x y h => (e i).injective (congrFun h ⟨i,rfl⟩), fun z => ?_⟩
      refine ⟨(e i).symm (z ⟨i,rfl⟩), ?_⟩
      funext ⟨k,hk⟩
      obtain rfl := hf hk
      exact (e _).apply_symm_apply _
    have : Unique (B.site j) := (hu j hj).symm ▸ inferInstanceAs (Unique Unit)
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, ?_⟩⟩
    funext i
    exact (hj ⟨i.val,i.property⟩).elim
  exact ⟨fun j => Equiv.ofBijective (g j) (hg j), hv⟩

private def right : Option κ → Site κ := Option.map some
private def hubs : Bool → Site κ := Bool.rec none (some none)

variable [Fintype κ] [DecidableEq κ]

private theorem front_relabel (A : Matrix I (∀ j, D j) ℂ) :
    (front A).Relabel (Raw.merge right (Raw.rows D A)) := by
  apply dummy right (by intro i j; cases i <;> cases j <;> simp [right])
    _ _ (Option.rec (Equiv.refl I) fun j => Equiv.refl (D j)) _ (fun _ => rfl)
  rintro (_|_|j) hj
  · exact (hj ⟨none,rfl⟩).elim
  · rfl
  · exact (hj ⟨some j,rfl⟩).elim

private theorem back_relabel (A : Matrix I (∀ j, D j) ℂ) :
    (back A).Relabel (Raw.merge some (Raw.rows D A)) := by
  apply dummy some (fun _ _ => Option.some.inj) _ _ (fun j => Equiv.refl _) _ (fun _ => rfl)
  rintro (_|j) hj
  · rfl
  · exact (hj ⟨j,rfl⟩).elim

omit [Fintype κ] in
open private Raw.diagonal_bool from ZilberPink.Spectrum.Splitting in
private theorem bridge_relabel [DecidableEq I] :
    (bridge κ I).Relabel (Raw.merge hubs (Raw.diagonal (Fintype.card I))) := by
  let e := Fintype.equivFin I
  refine dummy hubs (by intro i j; cases i <;> cases j <;> simp [hubs])
    (Raw.diagonal (Fintype.card I)) (bridge κ I) (Bool.rec e e) ?_ ?_
  · rintro (_|_|j) hj
    · exact (hj ⟨false,rfl⟩).elim
    · exact (hj ⟨true,rfl⟩).elim
    · rfl
  intro x
  rw [Raw.diagonal_bool]
  let i : I := x none
  let j : I := x (some none)
  change (1 : Matrix I I ℂ) i j = if e i = e j then 1 else 0
  simp [Matrix.one_apply]

private theorem hub_dist (a : ℝ) (ha : 0 < a) : dist (a:ℂ) ((-a:ℝ):ℂ) = 2*a := by
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sub_neg_eq_add,
    abs_of_pos (add_pos ha ha),two_mul]

theorem width_lower {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
    (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
    (h : κ → ℝ) (a : ℝ) (ha : 0 < a) : 2*a ≤ W (Config.of (sites h a)) := by
  have hb := F.pair_le (Config.of (sites h a)) (hw _) none (some none)
  rw [hd] at hb
  exact (hub_dist a ha).symm.le.trans hb

end Complement

namespace Adelic.Evaluation
open Complement
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ x y, W (Config.pair x y) = dist x y)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ) (v : InfinitePlace K) (a : ℝ)
    {I J : Type} [Fintype I] [Fintype J] {D E : κ → Type}
    [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
local notation "P" => U.complexPrice ht hw
local notation "C" => Config.of (Complement.sites h a)

theorem complex_front (A : Matrix I (∀ j, D j) ℂ) :
    P C v (front A) = P ((Placement.plane h).config a) v (Raw.rows D A) := by
  rw [U.complex_relabel ht hw C v (front_relabel A)]
  exact (U.complex_place ht hw C v (D:=(Placement.plane h).config a)
    right (funext fun i => by cases i <;> rfl) _).symm

theorem complex_spread (A : Matrix I (∀ j, D j) ℂ) (B : Matrix J (∀ j, E j) ℂ) :
    P C v (spread A B) = P ((Placement.plane h).config a) v (Raw.rows D A) *
      P ((Placement.plane h).config (-a)) v (Raw.rows E B) := by
  rw [← U.complex_relabel ht hw C v (spread_relabel A B),complex_times,complex_front,
    U.complex_relabel ht hw C v (back_relabel B)]
  exact congrArg (_ * ·) (U.complex_place ht hw C v (D:=(Placement.plane h).config (-a)) some rfl _).symm

include hd in
theorem log_bridge (ha : 0 < a) (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Real.log (P C v (bridge κ I)) = (2*a+τ/2)*Real.log (Fintype.card I) := by
  let T := Config.pair (a:ℂ) ((-a:ℝ):ℂ)
  have hp : T.point = (Complement.sites h a) ∘ hubs := funext fun i => by cases i <;> rfl
  rw [U.complex_relabel ht hw C v bridge_relabel,← U.complex_place ht hw C v (D:=T) hubs hp,
    complex_diagonal _ _ _ _ _ _ Fintype.card_pos,Real.log_rpow (by positivity),
    show W T = 2*a from (hd _ _).trans (hub_dist a ha)]

end Adelic.Evaluation
end
end ZilberPink.Spectrum

/-!
## Mixing the two sectors at opposite hubs

Weight the sectors by their shares of the total dimension.
The direct sum needs only a lower bound on its width. This
gives dimension-independent errors in the complementary row
estimate of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, §B4.
-/

namespace ZilberPink.Spectrum.Adelic
open Real
variable {m n : ℝ} (hm : 0 < m) (hn : 0 < n)
include hm hn

private theorem mixing {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (m+n)*log (m+n) - m*log m - n*log n ≤ (m+n)*log (x+y) - m*log x - n*log y := by
  have bound (z r : ℝ) (hz : 0 < z) (hr : 0 < r) :
      z*(log (m+n) + log r - (log z + log (x+y))) ≤ (m+n)*r/(x+y) - z := by
    have h := log_le_sub_one_of_pos (show 0 < (m+n)*r/(z*(x+y)) by positivity)
    rw [log_div (by positivity) (by positivity),log_mul (by positivity) hr.ne',
      log_mul hz.ne' (by positivity)] at h
    refine (mul_le_mul_of_nonneg_left h hz.le).trans_eq ?_
    field_simp
  have he : (m+n)*x/(x+y) + (m+n)*y/(x+y) = m+n := by
    rw [← add_div,← mul_add,mul_div_cancel_right₀ _ (add_pos hx hy).ne']
  linarith only [bound m x hm hx,bound n y hn hy,he]

theorem entropy_le_log_two :
    (m+n)*log (m+n) - m*log m - n*log n ≤ (m+n)*log 2 := by
  simpa only [one_add_one_eq_two,log_one,mul_zero,sub_zero] using
    mixing hm hn zero_lt_one zero_lt_one

/-- The last error allows the rational normalization by the ceiling of the square root. -/
theorem soft_two_hubs {a t w X Y y : ℝ} (ht : 0 < t) (hw : 0 < w) (hwa : 2*a+t ≤ w)
    (hx : (2*a+t)*log m ≤ X)
    (hy : (2*a+2*t)*log n - t*log (m+n) + y - 2*t*log 2 ≤ Y) :
    (2*a+t)*log (m+n) + n*y/(m+n) - t - 2*t*log 2 ≤ w*log (exp (X/w) + exp (Y/w)) := by
  have h := mixing hm hn (exp_pos (X/w)) (exp_pos (Y/w))
  rw [log_exp,log_exp] at h
  have hm' := mul_le_mul_of_nonneg_left (log_le_log hm (le_add_of_nonneg_right hn.le)) hm.le
  have hn' := mul_le_mul_of_nonneg_left (log_le_log hn (le_add_of_nonneg_left hm.le)) hn.le
  have he : 0 ≤ (m+n)*log (m+n) - m*log m - n*log n := by linarith only [hm',hn']
  have hc : n*log (m+n) - n*log n ≤ m+n := by
    have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [hm',entropy_le_log_two hm hn,mul_le_mul_of_nonneg_left h₂ (add_pos hm hn).le]
  have hu := (mul_le_mul_of_nonneg_right hwa he).trans (mul_le_mul_of_nonneg_left h hw.le)
  have cancel (z r : ℝ) : w*(z*(r/w)) = z*r := by field_simp
  rw [mul_sub w,mul_sub w,cancel,cancel] at hu
  apply le_of_mul_le_mul_left _ (add_pos hm hn)
  rw [mul_sub,mul_sub,mul_add,mul_div_cancel₀ _ (add_pos hm hn).ne']
  linarith only [hu,mul_le_mul_of_nonneg_left hx hm.le,mul_le_mul_of_nonneg_left hy hn.le,
    mul_le_mul_of_nonneg_left hc ht.le,show 0 ≤ m*t*log 2 by positivity]

end ZilberPink.Spectrum.Adelic

/-!
## A lower bound on the price of the two diagonal sectors

The same auxiliary rows occur on the input and output sides of
the transfer. Their positive-hub limit will cancel.
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Matrix Adelic Complement Real Filter
open scoped Topology
noncomputable section
variable (P : Data) {I J : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype J] [DecidableEq J] [Nonempty J]
    {D : P.κ → Type} [∀ j, Fintype (D j)]
local notation "m" => (Fintype.card I : ℝ)
local notation "n" => (Fintype.card J : ℝ)
local notation "price" => P.eval.complexPrice P.positive P.nonneg
local notation "site" => Placement.config (Placement.plane P.h)
local notation "plane" => Placement.plane P.h
local notation "L" => P.eval.hubLog P.positive P.nonneg plane P.place
local notation "L'" => P.opposite.eval.hubLog P.opposite.positive P.opposite.nonneg plane P.place

omit [DecidableEq J] in
theorem sector_bound (B : Matrix J (∀ j, D j) ℂ) (hb : B ≠ 0)
    (z : ℂ) (hz : 0 < ‖z‖) (hz' : -log (m+n)/2 - log 2 ≤ log ‖z‖)
    (a : ℝ) (ha : 0 < a) :
    let C := Config.of (Complement.sites P.h a)
    let S := (bridge P.κ I).plus (spread (z • B) B)
    let T := Raw.rows D B
    0 < price C P.place S ∧
      (2*a+P.τ/2)*log (m+n) + n*(L T a + L' T a)/(m+n) - P.τ/2 - P.τ*log 2 ≤
        log (price C P.place S) := by
  let C := Config.of (Complement.sites P.h a)
  let X := bridge P.κ I
  let Y := spread (z • B) B
  let T := Raw.rows D B
  let p := price C P.place
  let w := P.width C + P.τ/2
  have hw : 0 < w := add_pos_of_nonneg_of_pos (P.nonneg C) (half_pos P.positive)
  have hwa : 2*a+P.τ/2 ≤ w := add_le_add_left (width_lower P.family P.nonneg P.pair P.h a ha) _
  have hx := bridge_ne P.κ I
  have hy := spread_ne (smul_ne_zero (norm_pos_iff.mp hz) hb) hb
  have hX : 0 < p X := P.eval.complex_pos P.positive P.nonneg C P.place hx
  have hY : 0 < p Y := P.eval.complex_pos P.positive P.nonneg C P.place hy
  constructor
  · have he : p (X.plus Y) ^ w⁻¹ = p X ^ w⁻¹ + p Y ^ w⁻¹ :=
      P.eval.complex_direct_full P.positive P.nonneg C P.place X Y
    refine lt_of_le_of_ne (P.eval.complex_nonneg P.positive P.nonneg C P.place _) fun h => ?_
    change 0 = p (X.plus Y) at h
    rw [← h,Real.zero_rpow (inv_ne_zero hw.ne')] at he
    exact (show 0 < p X ^ w⁻¹ + p Y ^ w⁻¹ by positivity).ne he
  have hp (s : ℝ) : 0 < price (site s) P.place T :=
    P.eval.complex_pos P.positive P.nonneg _ _ ((Raw.rows_zero_iff D B).not.mpr hb)
  have hs : log (p Y) = (2*a+P.τ)*log n + (L T a + L' T a) + P.τ*log ‖z‖ := by
    have he : Raw.rows D (z • B) = T.replace (fun x => z * T.val x) := rfl
    change log (price (Config.of (Complement.sites P.h a)) P.place (spread (z • B) B)) = _
    rw [P.eval.complex_spread,he,P.eval.complex_scale]
    change log (‖z‖^P.τ * price (site a) P.place T * price (site (-a)) P.place T) = _
    have h₁ := hp a
    have h₂ := hp (-a)
    rw [log_mul (by positivity) h₂.ne',log_mul (by positivity) h₁.ne',log_rpow hz,
      Evaluation.hubLog,Evaluation.hubLog,P.opposite_price]
    change _ = (2*a+P.τ)*log n +
      (log (price (site a) P.place T) - (a+P.τ/2)*log n +
        (log (price (site (-a)) P.place T) - (a+P.τ/2)*log n)) + P.τ*log ‖z‖
    ring
  have hh := P.eval.logPrice_plus P.positive P.nonneg C P.place X Y hx hy
  change log (p (X.plus Y)) = _ at hh
  have hhx : (2*a+P.τ/2)*log m ≤ log (p X) :=
    (P.eval.log_bridge P.positive P.nonneg P.pair P.h P.place a ha I).ge
  have hhy : (2*a+2*(P.τ/2))*log n - (P.τ/2)*log (m+n) + (L T a + L' T a) -
      2*(P.τ/2)*log 2 ≤ log (p Y) := by
    rw [hs]
    linarith only [mul_le_mul_of_nonneg_left hz' P.positive.le]
  have h := soft_two_hubs (show 0 < m by positivity) (show 0 < n by positivity)
    (half_pos P.positive) hw hwa hhx hhy
  rw [show 2*(P.τ/2)=P.τ by ring] at h
  exact h.trans_eq hh.symm

end
end ZilberPink.Spectrum.Presentation.Data
