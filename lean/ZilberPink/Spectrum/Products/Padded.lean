import ZilberPink.Spectrum.Products.Displacement
import ZilberPink.Spectrum.Products.Warmth

/-!
# Identified presentations along a product of movements

Keep the concrete representatives of both endpoints when
taking products in the completed spaces. The minimal order
pairs the two identifications at each index.
-/

namespace ZilberPink.Spectrum.Presentation.Displacement
open Classical
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {M : Scales (L : Filter α)} {R : ℝ} {hr : 0 < R}

structure Template (H : Displacement M hr) where
  X : H.T.families hr
  Y : H.T.families hr
  hx : (H.T.shifted hr).Tails H.O ((H.T.calculus hr).point X)
  hy : (H.T.shifted hr).Tails H.O ((H.T.calculus hr).point Y)
  hx_eq : hx.point = H.x
  hy_eq : hy.point = H.y
  a : ∀ i, ((H.T.scale hr).P i).Identified (X.sys i)
  b : ∀ i, ((H.T.scale hr).P i).Identified (Y.sys i)

namespace Template
variable {H G : Displacement M hr} (J : H.Template) (K : G.Template)

def product : (H.product G).Template where
  X := Small.combine J.X K.X .minimal
  Y := Small.combine J.Y K.Y .minimal
  hx := H.T.tensor_point G.T hr J.X K.X ▸ (H.T.tensor G.T hr).tails J.hx K.hx
  hy := H.T.tensor_point G.T hr J.Y K.Y ▸ (H.T.tensor G.T hr).tails J.hy K.hy
  hx_eq := by
    change _ = (H.T.tensor G.T hr).complete H.O G.O H.x G.x
    rw [← J.hx_eq,← K.hx_eq,Shifted.CallProduct.complete_point]
    exact Shifted.Tails.point_congr _ _ (H.T.tensor_point G.T hr J.X K.X).symm
  hy_eq := by
    change _ = (H.T.tensor G.T hr).complete H.O G.O H.y G.y
    rw [← J.hy_eq,← K.hy_eq,Shifted.CallProduct.complete_point]
    exact Shifted.Tails.point_congr _ _ (H.T.tensor_point G.T hr J.Y K.Y).symm
  a i :=
    letI := Classical.decEq (H.T.V i × G.T.V i)
    WireCatalogue.identified_multiple (M.P i) (H.T.catalogue i) (G.T.catalogue i) _ _ (J.a i) (K.a i)
  b i :=
    letI := Classical.decEq (H.T.V i × G.T.V i)
    WireCatalogue.identified_multiple (M.P i) (H.T.catalogue i) (G.T.catalogue i) _ _ (J.b i) (K.b i)

def power : (n : ℕ) → (H.power n).Template
  | 0 => J
  | 1 => J
  | n+2 => (power (n+1)).product J

end Template
end
end ZilberPink.Spectrum.Presentation.Displacement

/-!
## Sublinear displacement of wire templates

On the nth tensor power use a gathering distance increased
by a factor of the square root of n. The energy grows only
linearly. This suffices for the mixed term to vanish.
-/

namespace ZilberPink.Spectrum.Presentation.Displacement
open Filter Heat
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {M : Scales (L : Filter α)} {R : ℝ} {hr : 0 < R}
    {A B : Displacement M hr}

theorem slow_of_linear {C : ℝ} (h : ∀ n : ℕ, 1 ≤ n → (A.power n).length^2 ≤ C*n) : A.Slow := by
  let d (n : ℕ) := (A.power n).length / (n:ℝ)
  have hd (n : ℕ) : 0 ≤ d n := div_nonneg dist_nonneg (Nat.cast_nonneg _)
  have tend : Tendsto (fun n => d n ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    unfold d
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hp),show C/(n:ℝ)*(n:ℝ)^2=C*n by field_simp]
    exact h n hn
  change Tendsto d atTop (𝓝 0)
  simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (hd _),Real.sqrt_zero] using tend.sqrt

namespace Template
variable (J : A.Template) (K : B.Template)
def heat (i : α) := energy (M.P i).h (Alphabet (A.T.catalogue i).D (J.Y.sys i).μ)
def cold (i : α) (j : (M.P i).κ) : Prop := Subsingleton (Alphabet (A.T.catalogue i).D (J.X.sys i).μ j)

theorem heat_product (i : α) : (J.product K).heat i = J.heat i + K.heat i := by
  classical
  exact (A.T.catalogue i).energy_multiple (M.P i) (B.T.catalogue i) (J.Y.sys i) (K.Y.sys i) (J.b i) (K.b i)

theorem cold_product (i : α) (j : (M.P i).κ) (h : J.cold i j) (h' : K.cold i j) :
    (J.product K).cold i j :=
  (A.T.catalogue i).subsingleton_multiple (M.P i) (B.T.catalogue i) (J.X.sys i) (K.X.sys i) j h h'

theorem heat_power (n : ℕ) (i : α) : (J.power (n+1)).heat i = (n+1:ℕ) * J.heat i := by
  induction n with
  | zero =>
    change J.heat i = (↑(1:ℕ):ℝ) * J.heat i
    rw [Nat.cast_one,one_mul]
  | succ n ih =>
    change ((J.power (n+1)).product J).heat i = _
    rw [heat_product,ih]
    push_cast
    ring

theorem cold_power (n : ℕ) (i : α) (j : (M.P i).κ) (h : J.cold i j) : (J.power (n+1)).cold i j := by
  induction n with
  | zero => exact h
  | succ n ih => exact (J.power (n+1)).cold_product J i j ih h

theorem slow {C : ℝ} (hc : 0 ≤ C) (h : A.T.Warm hr J.X J.Y 1 C) : A.Slow := by
  refine slow_of_linear (C:=4*(2*C+1)^2*Real.exp (2*C+1)) ?_
  rintro (_|n) hn
  · omega
  let K := J.power (n+1)
  let u := Real.sqrt (n+1:ℕ)
  have hu : 0 < u := by unfold u; positivity
  have h₁ : 1 ≤ u := by unfold u; exact Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have h₂ : u^2 = (n+1:ℕ) := Real.sq_sqrt (by positivity)
  have hk : (A.power (n+1)).T.Warm hr K.X K.Y u C := by
    filter_upwards [h] with i hi
    obtain ⟨o,ho,hcold,hm,hy,he⟩ := hi
    refine ⟨o,ho,fun j hj => J.cold_power n i j (hcold j hj),hm,
      hy.trans (mul_le_mul_of_nonneg_left h₁ hr.le),?_⟩
    change J.heat i ≤ _ at he
    change (J.power (n+1)).heat i ≤ _
    rw [heat_power,mul_pow,h₂]
    rw [mul_one] at he
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
  have hv := (A.power (n+1)).T.warm_dist hr K.X K.Y K.a K.b hu hc hk K.hx K.hy
  rw [K.hx_eq,K.hy_eq,h₂] at hv
  exact hv.trans_eq (by ring)

end Template
end
end ZilberPink.Spectrum.Presentation.Displacement

/-!
## Four endpoints with different spectator temperatures

Only the spectator requires sublinear displacement from a
common reference. The main endpoints can be arbitrary points
of the chosen completed component. At one evaluation this
gives the correction needed in Appendix A.2 of the manuscript.
Identifying the Hodge operands and comparing the corrections
between two places require further arguments.
-/

namespace ZilberPink.Spectrum.Presentation.Small
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {M : Scales (L : Filter α)}
    (T S : Small M) {R : ℝ} (hr : 0 < R)

variable (O : (T.calculus hr).Space) (P : (S.calculus hr).Space)
local notation "X" => Shifted.Complete (T.shifted hr) O
local notation "Y" => Shifted.Complete (S.shifted hr) P

def midpoint (x y : X) : X := ((T.shifted hr).midpoints O).half x y

def padded (x y : X) (u v : Y) :=
  (T.mul S).midpoint hr ((T.tensor S hr).map O P)
    ((T.tensor S hr).complete O P x u) ((T.tensor S hr).complete O P y v)

theorem padded_dist (x y z w : X) (u v a b c : Y)
    (hu : (S.step hr P c u).Slow) (hv : (S.step hr P c v).Slow)
    (ha : (S.step hr P c a).Slow) (hb : (S.step hr P c b).Slow) :
    dist (T.padded S hr O P x y u v) (T.padded S hr O P z w a b)^2 =
      dist (T.midpoint hr O x y) (T.midpoint hr O z w)^2 +
      dist (S.midpoint hr P u v) (S.midpoint hr P a b)^2 := by
  let A := T.step hr O (T.midpoint hr O x y) (T.midpoint hr O z w)
  let B := S.step hr P (S.midpoint hr P u v) (S.midpoint hr P a b)
  have hs : B.Slow := S.slow_around hr P c _ _
    (S.slow_midpoint hr P _ _ _ hu hv) (S.slow_midpoint hr P _ _ _ ha hb)
  unfold padded midpoint
  rw [←(T.tensor S hr).product_half,←(T.tensor S hr).product_half]
  exact A.pythagoras B hs


end
end ZilberPink.Spectrum.Presentation.Small

/-!
## The midpoint correction for four heated wire templates

The four heated systems can have different bounds. They
use a common cold reference and the same signal units.
-/

namespace ZilberPink.Spectrum.Presentation.Small
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {M : Scales (L : Filter α)}
    (T S : Small M) {R : ℝ} (hr : 0 < R)

open Classical
variable (O : (T.calculus hr).Space) (A : S.families hr)
    (a : ∀ i, ((S.scale hr).P i).Identified (A.sys i))
local notation "P" => Calculus.point (S.calculus hr) A
local notation "Y" => Shifted.Complete (S.shifted hr) P

structure Spectator where
  B : S.families hr
  b : ∀ i, ((S.scale hr).P i).Identified (B.sys i)
  C : ℝ
  nonneg : 0 ≤ C
  warm : S.Warm hr A B 1 C

def heated (b : S.Spectator hr A) : Y :=
  (S.heated_tails hr A b.B a b.b b.nonneg b.warm).point

def reference : Y := ((S.shifted hr).tails_bounded P ((S.shifted hr).anchor P)).point

theorem slow_heated (b : S.Spectator hr A) :
    (S.step hr P (S.reference hr A) (S.heated hr A a b)).Slow := by
  let K : (S.step hr P (S.reference hr A) (S.heated hr A a b)).Template :=
    ⟨A,b.B,(S.shifted hr).tails_bounded P ((S.shifted hr).anchor P),
      S.heated_tails hr A b.B a b.b b.nonneg b.warm,rfl,rfl,a,b.b⟩
  exact K.slow b.nonneg b.warm

theorem heated_midpoints (x y z w : (T.shifted hr).Complete O)
    (u v b c : S.Spectator hr A) :
    let H := S.heated hr A a
    dist (T.padded S hr O P x y (H u) (H v)) (T.padded S hr O P z w (H b) (H c))^2 =
      dist (T.midpoint hr O x y) (T.midpoint hr O z w)^2 +
      dist (S.midpoint hr P (H u) (H v)) (S.midpoint hr P (H b) (H c))^2 :=
  T.padded_dist S hr O P x y z w _ _ _ _ _
    (S.slow_heated hr A a u) (S.slow_heated hr A a v)
    (S.slow_heated hr A a b) (S.slow_heated hr A a c)

end
end ZilberPink.Spectrum.Presentation.Small

/-!
## Ungated layouts of a common register

A numbering of the cloud words identifies each wire presentation.
For the midpoint formula it suffices that the reference register
occupies one site of height zero and the other layouts have bounded
energy in signal units. The scale assumptions control the remaining
terms in the heat estimate.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Classical
noncomputable section
variable {α : Type*} {L : Ultrafilter α}

structure Layouts (M : Scales (L : Filter α)) (γ : Type) where
  V : α → Type
  [finite : ∀ i, Fintype (V i)]
  [inh : ∀ i, Nonempty (V i)]
  D : ∀ i, γ → (M.P i).κ → Type
  [letters : ∀ i t j, Fintype (D i t j)]
  e : ∀ i t, (∀ j, D i t j) ≃ V i

attribute [instance] Layouts.finite Layouts.inh Layouts.letters

namespace Layouts
variable {M : Scales (L : Filter α)} {γ : Type} [Fintype γ] (H : Layouts M γ)
    {R : ℝ} (hr : 0 < R)

abbrev small : Small M where
  V := H.V
  catalogue i :=
    { γ := γ
      X := fun _ => H.V i
      D := H.D i
      E := H.D i
      inh := fun t j => ⟨(H.e i t).symm (Classical.choice (H.inh i)) j⟩
      rows := H.e i
      letter := fun _ _ => Function.Embedding.refl _ }

def wire (t : γ) : H.small.families hr :=
  (H.small.scale hr).wire (fun _ => t) hr (fun _ => rfl)

def identified (t : γ) (i : α) : ((H.small.scale hr).P i).Identified ((H.wire hr t).sys i) := by
  refine ((H.small.scale hr).P i).identifiedWire t (H.e i t) ?_
  ext v x
  change (if x = (H.e i t).symm v then 1 else 0) = (1 : Matrix (H.V i) (H.V i) ℂ) v (H.e i t x)
  simp only [Equiv.eq_symm_apply,Matrix.one_apply,eq_comm]

theorem alphabet_wire (t : γ) (i : α) (j : (M.P i).κ) :
    Fintype.card (Alphabet ((H.small.scale hr).P i).D ((H.wire hr t).sys i).μ j) =
      Fintype.card (H.D i t j) :=
  ((H.small.scale hr).P i).alphabet_wire t j

variable (s t : γ) {C : ℝ}
    (h₀ : ∀ᶠ i in (L : Filter α), ∃ o, (M.P i).h o = 0 ∧ ∀ j, j ≠ o → Subsingleton (H.D i s j))
    (h : ∀ᶠ i in (L : Filter α), Heat.energy (M.P i).h (H.D i t) ≤ C*R^2)

include h₀ h in
theorem warm : H.small.Warm hr (H.wire hr s) (H.wire hr t) 1 (max 0 (max C M.sizes.choose)) := by
  have hd := M.allowance_zero (fun _ => 1) (by simp)
  filter_upwards [h₀,h,M.sizes.choose_spec,hd.eventually (gt_mem_nhds hr)] with i hi he hn ha
  obtain ⟨o,ho,hj⟩ := hi
  refine ⟨o,ho,?_,hn.2.1.trans ((le_max_right _ _).trans (le_max_right _ _)),?_,?_⟩
  · intro j hne
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [alphabet_wire]
    exact Fintype.card_le_one_iff_subsingleton.mpr (hj j hne)
  · linarith only [ha,(M.P i).height_le_allowance 1,(M.P i).positive]
  rw [mul_one]
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (sq_nonneg R)))
  exact (Finset.sum_congr rfl fun j _ =>
    congrArg (fun n : ℕ => (M.P i).h j ^ 2 * Real.log n) (H.alphabet_wire hr t i j)).le

def spectator : H.small.Spectator hr (H.wire hr s) :=
  ⟨H.wire hr t,H.identified hr t,_,le_max_left _ _,H.warm hr s t h₀ h⟩

end Layouts
end
end ZilberPink.Spectrum.Presentation
