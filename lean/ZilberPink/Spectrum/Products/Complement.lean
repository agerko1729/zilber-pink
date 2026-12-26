import ZilberPink.Spectrum.Products.Change
import ZilberPink.Spectrum.Products.Diagonal

/-!
# Volume of a whole register

Decoding the full register gives a wire between the two hubs.
There is no auxiliary sector, so the opposite register suffices
as a resource. The only error in the volume comes from the
number of wire blocks. See §B4 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Complement
open Adelic Adelic.Operator Presentation Tensor Filter
open scoped Topology
noncomputable section
variable (P : Data) {L : Type} [Fintype L] [Nonempty L] {D : P.κ → Type} [∀ j, Fintype (D j)]
    (u : L ↪ ∀ j, D j) (Q : Blocks u) {a : ℝ}

local notation "p" => P.eval.complexPrice P.positive P.nonneg
local notation "T" => Raw.rows D (labels u)
local notation "R" => resource (K:=P.K) u
local notation "H" => Placement.config (Placement.plane P.h)
local notation "C" => Config.of (sites P.h a)
local notation "m" => (Fintype.card L : ℝ)

private theorem upper :
    Real.log (p (H a) P.place T) ≤ P.family.prices (H a) (ofRaw R) + P.τ/2*Real.log m := by
  classical
  let i := Classical.arbitrary L
  let X : Regular (Option P.κ) P.K := ⟨R, Option.rec i (u i), by simp [resource,Raw.rows]⟩
  have hn : (Scaled.placesNorm (.inl P.place)).norm X.val = Real.sqrt m := by
    let e : L × (∀ i, D i) ≃ X.val.Index := (Equiv.piOptionEquivProd (β:=X.val.site)).symm
    change Real.sqrt (∑ x, ‖P.place.embedding (X.val.val x)‖^2) = _
    rw [← e.sum_comp,Fintype.sum_prod_type]
    have hs (l : L) (x : ∀ j, D j) :
        ‖P.place.embedding (X.val.val (e (l,x)))‖^2 = if x = u l then 1 else 0 := by
      change ‖P.place.embedding (@ite P.K (x = u l) (Classical.propDecidable _) 1 0)‖^2 = _
      split <;> simp
    simp [hs]
  have he : X.val.mapField P.place.embedding = T := by
    apply congrArg (T).replace
    funext x
    simp [X,resource,labels,Raw.rows,apply_ite]
  have hh := log_price_le P.family P.τ (H a) X (.inl P.place) P.eval
  rw [hn,Real.log_sqrt (by positivity)] at hh
  rw [← he,P.eval.complex_map]
  exact hh.trans_eq (by ring)

open private select_if from ZilberPink.Spectrum.Products.Restriction in
private theorem lower (ha : 0 < a) :
    (2*a + P.τ/2)*Real.log m ≤ Real.log (p (H a) P.place T) + P.family.prices (H (-a)) (ofRaw R) := by
  classical
  let X := front (labels u)
  let Y := bridge P.κ L
  let e (y : Y.Index) : X.Index := pack (y none) () (u (y (some none)))
  have hi : Function.Injective e := by
    intro x y h
    funext j
    rcases j with (_|_|j)
    · exact congrFun h none
    · exact u.injective (funext fun i => congrFun h (some (some i)))
    rfl
  let M (y : Y.Index) (x : X.Index) := if x = e y then (1:P.K) else 0
  have hb : Bound (.inl P.place) M 1 := by
    intro f
    have he (y) : act M f y = f (e y) := by simp [act,M]
    simp only [he,one_pow,one_mul]
    let g (x) := ‖P.place.embedding (f x)‖^2
    change ∑ y, g (e y) ≤ ∑ x, g x
    rw [← Finset.sum_image hi.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hY : Y.val = act (fun y x => P.place.embedding (M y x)) X.val := by
    funext y
    have hv : Y.val y = X.val (e y) := by
      have he (i j : L) : (1 : Matrix L L ℂ) i j = labels u i (u j) := by
        simp [Matrix.one_apply,labels,u.injective.eq_iff,eq_comm]
      exact he _ _
    simp [act,M,apply_ite,hv]
  let Z := kernel X Y M
  have hr : Z.Restr (R).pad := by
    let f : ∀ i, Z.site i → (R).pad.site i := Option.rec (fun _ => ())
      (Option.rec (fun z => z.1) (fun _ z => z.2))
    let q : ∀ i, Z.site i → Prop := Option.rec (fun z => z.2 = z.1) (fun _ _ => True)
    refine select_if _ _ f q fun z => ?_
    simp only [Z,kernel,M,Raw.pad,resource,Raw.rows,f,Option.forall,q,implies_true,and_true]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    simp [e,pack,funext_iff,Option.forall]
    exact fun _ => ⟨fun h => funext h.2, fun h => ⟨rfl,congrFun h⟩⟩
  have hp : P.family.prices C (ofRaw Z) ≤ P.family.prices (H (-a)) (ofRaw R) := by
    have he := P.family.compatible (H (-a)) C some rfl (ofRaw R)
    rw [place_some] at he
    refine (mul_le_mul_of_nonneg_left ?_ (P.nonneg C)).trans_eq he.symm
    exact log_mono _ (fun _ _ h => P.family.mono C _ _ (blocked_of_le h)) (restricts.mpr hr)
  have hz := P.eval.complex_kernel_bound P.positive P.nonneg C P.place X Y M hY zero_le_one hb
  rw [Real.one_rpow,mul_one] at hz
  have hy := P.eval.complex_pos P.positive P.nonneg C P.place (bridge_ne P.κ L)
  have hx := pos_of_mul_pos_left (hy.trans_le hz) (Real.exp_pos _).le
  have hh := Real.log_le_log hy hz
  rw [Real.log_mul hx.ne' (Real.exp_ne_zero _), Real.log_exp,
    P.eval.log_bridge P.positive P.nonneg P.pair P.h P.place a ha L] at hh
  change _ ≤ Real.log (p C P.place (front (labels u))) + _ at hh
  rw [P.eval.complex_front] at hh
  exact hh.trans (add_le_add le_rfl hp)

theorem whole_volume :
    |P.rowVolume (labels u)| ≤ m * ((∑ j, |P.h j|) * Real.log (Fintype.card Q.β)) := by
  let c := (∑ j, |P.h j|) * Real.log (Fintype.card Q.β)
  let d := (∑ j, (P.h j)^2) * Real.log m / 2
  let f := P.eval.hubLog P.positive P.nonneg (Placement.plane P.h) P.place T
  have bound (a : ℝ) (ha : 0 < a) : |f a| ≤ d / a + c := by
    have hp := Q.resource_bound P.family P.nonneg P.pair P.h ha
    have hn := Q.resource_bound P.opposite.family P.opposite.nonneg P.opposite.pair P.h ha
    have he : P.opposite.family.prices (H a) (ofRaw R) = P.family.prices (H (-a)) (ofRaw R) :=
      congrArg (fun q => P.family.prices (Config.of q) (ofRaw R)) (Placement.reflection_site P.h a)
    have hm := he.symm.trans_le hn
    have hx : (a + (∑ j, (P.h j)^2)/(2*a))*Real.log m + c = a*Real.log m + d/a + c := by
      unfold d
      ring
    change |Real.log (p (H a) P.place T) - (a + P.τ/2)*Real.log m| ≤ _
    rw [abs_le]
    constructor
    · linarith only [lower P u ha,hm.trans_eq hx]
    linarith only [upper P u (a:=a),hp.trans_eq hx]
  have hf := P.eval.fullRank_limit P.positive P.nonneg P.pair P.h P.place T
    (Raw.rows_ne_of_rank D _ (labels_full u)) ((Raw.rows_hubRank D _).trans (labels_full u))
  have hg : Tendsto (fun a : ℝ => d/a+c) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds.div_atTop (a:=d) tendsto_id).add_const c
  have ht := le_of_tendsto_of_tendsto hf.abs hg ((eventually_gt_atTop (0:ℝ)).mono bound)
  unfold Data.rowVolume
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

end
end ZilberPink.Spectrum.Complement

/-!
## Comparing complementary rows at finite hub distance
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
variable (G : Matrix (I ⊕ J) (I ⊕ J) ℂ) (u : (I ⊕ J) ↪ ∀ j, D j) (T : Complement.Blocks u)
local notation "X" => Raw.rows D (part G u)
local notation "Y" => Raw.rows D (rest G u)
local notation "H" => ∑ j, |P.h j|
local notation "q" => ∑ j, (P.h j)^2
local notation "b₀" => log (Fintype.card T.β)

theorem unitary_finite (hG : G.det ≠ 0) (hu : G*Gᴴ = 1) (a : ℝ) (ha : 0 < a) :
    n*(L Y a + L' Y a)/(m+n) ≤ L (Raw.plus X Y) a +
      q/(2*a)*log (m+n) + H*(b₀ + log 2) + P.τ*(1/2+log 2) := by
  let A := G.submatrix Sum.inl id
  let B := rest G u
  let C := Config.of (Complement.sites P.h a)
  have hd : (Fintype.card (I ⊕ J):ℝ) = m+n := by simp
  obtain ⟨b,hz,hb,hz'⟩ := transfer_scalar P.place (D:=Fintype.card (I ⊕ J)) Fintype.card_pos
  rw [hd] at hz'
  let z := P.place.embedding b
  let S := (bridge P.κ I).plus (spread (z • B) B)
  have hB : B ≠ 0 := (Raw.rows_zero_iff D B).not.mp (Raw.rows_ne_of_rank D B (rest_full G u hG))
  obtain ⟨hs,hl⟩ := P.sector_bound (I:=I) B hB z hz hz' a ha
  let f := price (site a) P.place (Raw.plus X Y)
  have hf : price C P.place (front (initial A B u)) = f := by
    refine (P.eval.complex_front P.positive P.nonneg P.h P.place a _).trans ?_
    exact (P.eval.complex_relabel P.positive P.nonneg (site a) P.place
      (Raw.rows_tagRows_plus D D (part G u) B)).symm
  let k := (a+q/(2*a))*log (m+n) + H*(b₀ + log 2)
  have he : price C P.place S ≤ f * exp k := by
    have h := channel_bound P A B u T b hb ha
    rw [hd] at h
    exact (P.eval.unitary_channel P.positive P.nonneg P.h P.place a G hu (z • B)
      (labels u)).trans (h.trans_eq (congrArg (· * exp k) hf))
  have hlog := hl.trans (log_le_log hs he)
  have hpos : 0 < f := pos_of_mul_pos_left (hs.trans_le he) (exp_pos k).le
  rw [log_mul hpos.ne' (exp_ne_zero _),log_exp] at hlog
  have hU : L (Raw.plus X Y) a = log f - (a+P.τ/2)*log (m+n) := by
    rw [←hd]
    rfl
  rw [hU]
  change (2*a+P.τ/2)*log (m+n) + n*(L Y a + L' Y a)/(m+n) -
    P.τ/2 - P.τ*log 2 ≤ log f + k at hlog
  unfold k at hlog
  linarith only [hlog]

end
end ZilberPink.Spectrum.Presentation.Data

/-!
## Opposite rows after taking the distant hub limit

The dimension is fixed during this first limit. The entire
contribution of the auxiliary rows on the original hub cancels.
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
variable (G : Matrix (I ⊕ J) (I ⊕ J) ℂ) (u : (I ⊕ J) ↪ ∀ j, D j) (T : Complement.Blocks u)
local notation "X" => Raw.rows D (part G u)
local notation "Y" => Raw.rows D (rest G u)
local notation "H" => ∑ j, |P.h j|
local notation "q" => ∑ j, (P.h j)^2
local notation "b₀" => log (Fintype.card T.β)

local notation "V" => P.eval.hubVolume P.positive P.nonneg plane P.place
local notation "V'" => P.opposite.eval.hubVolume P.opposite.positive P.opposite.nonneg plane P.place

theorem unitary_side (hG : G.det ≠ 0) (hu : G*Gᴴ = 1) :
    P.opposite.rowVolume (rest G u) - P.rowVolume (part G u) ≤
      (Fintype.card (I ⊕ J):ℝ) * (H*(b₀+2*log 2)+P.τ*(1/2+log 2)) := by
  have hf := part_full G u hG
  have hg := rest_full G u hG
  have hx := Raw.rows_ne_of_rank D _ hf
  have hy := Raw.rows_ne_of_rank D _ hg
  have tx : Tendsto (L X) atTop (𝓝 (V X)) :=
    P.eval.fullRank_limit P.positive P.nonneg P.pair P.h P.place _ hx ((Raw.rows_hubRank D _).trans hf)
  have ty : Tendsto (L Y) atTop (𝓝 (V Y)) :=
    P.eval.fullRank_limit P.positive P.nonneg P.pair P.h P.place _ hy ((Raw.rows_hubRank D _).trans hg)
  have tz : Tendsto (L' Y) atTop (𝓝 (V' Y)) :=
    P.opposite.eval.fullRank_limit P.opposite.positive P.opposite.nonneg P.opposite.pair
      P.h P.place _ hy ((Raw.rows_hubRank D _).trans hg)
  let e := Placement.excess P.width P.h
  let E := (m+n)*log (m+n)-m*log m-n*log n
  let r := m*V X + n*V Y + e*E
  have txy : Tendsto (L (Raw.plus X Y)) atTop (𝓝 (r/(m+n))) :=
    P.eval.hubLog_plus P.positive P.nonneg P.pair P.h P.place X Y hx hy tx ty
  have tr : Tendsto (fun a : ℝ => q/(2*a)*log (m+n)) atTop (𝓝 0) := by
    have ht : Tendsto (fun a : ℝ => (q/2)/a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [div_div,zero_mul] using ht.mul_const (log (m+n))
  let c := H*(b₀+log 2)
  let t := P.τ*(1/2+log 2)
  have k : n*(V Y+V' Y)/(m+n) ≤ r/(m+n)+0+c+t := by
    refine le_of_tendsto_of_tendsto (((ty.add tz).const_mul n).div_const (m+n))
      ((((txy.add tr).add_const c).add_const t)) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with a ha
    exact P.unitary_finite G u T hG hu a ha
  have hd : 0 < m+n := by positivity
  have h := (div_le_iff₀ hd).mp k
  rw [add_zero,add_mul,add_mul,div_mul_cancel₀ _ hd.ne'] at h
  obtain ⟨he,he'⟩ := Placement.excess_bounds P.family P.nonneg P.pair P.h
  have err : e*E ≤ H*((m+n)*log 2) :=
    (mul_le_mul_of_nonneg_left (entropy_le_log_two (by positivity) (by positivity)) he).trans
      (mul_le_mul_of_nonneg_right he' (by positivity))
  rw [Fintype.card_sum,Nat.cast_add]
  change n*V' Y - m*V X ≤ (m+n)*(H*(b₀+2*log 2)+t)
  unfold r c at h
  linarith only [h,err]

end
end ZilberPink.Spectrum.Presentation.Data

/-!
## Complementary row volumes

The difference of the two totals at opposite hubs is the
temperature times the log determinant, up to an error per
register dimension. Its bound does not depend on the basis
or on the relative sizes of the two sets of rows. See §B4 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Matrix Complement
noncomputable section
variable (P : Data) {I J : Type} [Fintype I] [Fintype J]
    {D : P.κ → Type} [∀ j, Fintype (D j)]

theorem rowVolume_submatrix (A : Matrix I (∀ j, D j) ℂ) (e : J ≃ I) :
    P.rowVolume (A.submatrix e id) = P.rowVolume A := by
  unfold rowVolume
  rw [P.eval.hubVolume_rows_submatrix,Fintype.card_congr e]

theorem rowVolume_empty [IsEmpty I] (A : Matrix I (∀ j, D j) ℂ) :
    P.rowVolume A = 0 := by simp [rowVolume]

variable [DecidableEq I] [DecidableEq J] (G : Matrix (I ⊕ J) (I ⊕ J) ℂ)
    (u : (I ⊕ J) ↪ ∀ j, D j) (T : Complement.Blocks u) (hG : G.det ≠ 0) (hu : G*Gᴴ = 1)

include hG hu in
private theorem part_whole [IsEmpty J] : P.rowVolume (part G u) = P.rowVolume (labels u) := by
  have he : ‖G.det‖ = 1 := by
    have ht := congrArg (fun A : Matrix (I ⊕ J) (I ⊕ J) ℂ => ‖A.det‖) hu
    simp only [det_mul,det_conjTranspose,norm_mul,norm_star,det_one,norm_one] at ht
    nlinarith only [ht,norm_nonneg G.det]
  change P.rowVolume ((G * labels u).submatrix (Equiv.sumEmpty I J).symm id) = _
  rw [P.rowVolume_submatrix,P.rowVolume_mul _ (labels_full u) G hG,he,Real.log_one,mul_zero,add_zero]

local notation "cost" => (Fintype.card (I ⊕ J):ℝ) *
  ((∑ j, |P.h j|)*(Real.log (Fintype.card T.β) + 2*Real.log 2) + P.τ*(1/2+Real.log 2))

include hG hu in
private theorem unitary_empty [IsEmpty J] :
    |P.rowVolume (part G u) - P.opposite.rowVolume (rest G u)| ≤ cost := by
  rw [P.opposite.rowVolume_empty (rest G u),sub_zero]
  rcases isEmpty_or_nonempty I with h|h
  · simp [rowVolume_empty]
  rw [part_whole P G u hG hu]
  refine (whole_volume P u T).trans ?_
  have hτ := P.positive
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_add]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

include hG hu in
private theorem unitary_complement :
    |P.rowVolume (part G u) - P.opposite.rowVolume (rest G u)| ≤ cost := by
  rcases isEmpty_or_nonempty J with hj|hj
  · exact unitary_empty P G u T hG hu
  rcases isEmpty_or_nonempty I with hi|hi
  · have h := unitary_empty P.opposite (exchange G) (swapLabels u) T.swap
      (exchange_det G hG) (exchange_unit G hu)
    erw [part_exchange G u,rest_exchange G u hG,P.rowVolume_opposite_opposite (part G u),
      Fintype.card_congr (Equiv.sumComm J I),abs_sub_comm] at h
    exact h
  have h := P.opposite.unitary_side (exchange G) (swapLabels u) T.swap
    (exchange_det G hG) (exchange_unit G hu)
  erw [part_exchange G u,rest_exchange G u hG,P.rowVolume_opposite_opposite (part G u),
    Fintype.card_congr (Equiv.sumComm J I)] at h
  exact abs_sub_le_iff.mpr ⟨h,P.unitary_side G u T hG hu⟩

include hG in
theorem complement :
    |P.rowVolume (part G u) - P.opposite.rowVolume (rest G u) - P.τ*Real.log ‖G.det‖| ≤ cost := by
  obtain ⟨U,hdet,hunit,he⟩ := P.complement_basis G u hG
  rw [he,add_sub_cancel_right]
  exact unitary_complement P U u T hdet hunit

end
end ZilberPink.Spectrum.Presentation.Data
