import ZilberPink.Spectrum.Square.Prices
import ZilberPink.Spectrum.Square.Grid

/-!
# The label budget on the square

Choose the cost per label before choosing the mesh. Either the
scaffold alone is expensive enough or its widths are nearly
minimal, in which case the hidden sites are close in mean.
-/

namespace ZilberPink.Spectrum.Square
open Tensor
noncomputable section

structure Budget (H δ : ℝ) where
  q : ℕ
  label_pos : 0 < q
  price_pos : 2 < Real.log q
  η : ℝ
  eta_pos : 0 < η
  eta_one : η ≤ 1
  mean_le : 312*η ≤ δ
  price_le : H ≤ Real.log q * η^2
  ξ : ℝ
  pos : 0 < ξ
  small : ξ ≤ η^2
  anchor : ξ ≤ δ
  loss : 12*ξ*Real.log q ≤ 1

theorem budget (H : ℝ) {δ : ℝ} (hδ : 0 < δ) : Nonempty (Budget H δ) := by
  let η := min 1 (δ/312)
  have hp : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨q,hq⟩ := exists_nat_gt (Real.exp (max 2 (H/η^2)))
  have hq' : (0:ℝ) < q := (Real.exp_pos _).trans hq
  have h := (Real.lt_log_iff_exp_lt hq').mpr hq
  have hh : 2 < Real.log q := (le_max_left _ _).trans_lt h
  have hm : H ≤ Real.log q * η^2 := (div_le_iff₀ (sq_pos_of_pos hp)).mp ((le_max_right _ _).trans h.le)
  let ξ := min (min (η^2) δ) (1/(12*Real.log q))
  have hmul : 0 < 12*Real.log q := by linarith
  refine ⟨⟨q,Nat.cast_pos.mp hq',hh,η,hp,min_le_left _ _,?_,hm,ξ,lt_min (lt_min (sq_pos_of_pos hp) hδ)
    (by positivity),(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),?_⟩⟩
  · linarith only [min_le_right 1 (δ/312)]
  linarith only [(le_div_iff₀ hmul).mp (show ξ ≤ 1/(12*Real.log q) from min_le_right _ _)]

variable {H δ : ℝ} (b : Budget H δ) {J a v : ℝ}

theorem Budget.mean (hJ : 1 ≤ J) : 78*b.η*(J+1)^2 ≤ δ*J^2 := by
  have h : (J+1)^2 ≤ 4*J^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right b.mean_le (sq_nonneg J),
    mul_le_mul_of_nonneg_left h b.eta_pos.le]

theorem Budget.lower (hJ : 1 ≤ J) (hwidth : 2*(J+1)*(1-3*b.ξ) ≤ a) (hv : 0 ≤ v)
    (hprice : a ≤ (2+b.η^2)*(J+1) → J*(H-1/2) ≤ v) :
    J*(2*Real.log b.q+H-1) ≤ a*Real.log b.q + v := by
  have hp : 0 ≤ Real.log b.q := by linarith only [b.price_pos]
  by_cases h : a ≤ (2+b.η^2)*(J+1)
  · have hx := mul_le_mul_of_nonneg_left b.loss (show 0 ≤ J+1 by linarith)
    linarith only [mul_le_mul_of_nonneg_right hwidth hp,hx,hprice h,b.price_pos]
  have hx := mul_le_mul_of_nonneg_left b.price_le (show 0 ≤ J by linarith)
  linarith only [hv,hJ,hx,hp,mul_nonneg (sq_nonneg b.η) hp,
    mul_le_mul_of_nonneg_right (le_of_not_ge h) hp]

end
end ZilberPink.Spectrum.Square

/-!
## A lower test at a refined lattice scale

For §A4 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, the small-step bounds use the fine scale dJ. Apply
minimality to the pulled-back family at scale J. This gives the
lower bound at offsets multiplied by d.
-/

namespace ZilberPink.Spectrum.Micro
open Square
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
  (G : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
  (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)
  (hm : G.IsMinimal)
include hw hd hdil hm

theorem lower_test (C : Config Site) (T : Tensor C.leg K) {η : ℝ} (hη : 0 < η) :
    ∃ (d : ℕ) (F : Finset (Test K)) (E : Finset (Site × Site)) (δ : ℝ),
      0 < d ∧ 0 < δ ∧ ∀ (J : ℕ) (P : Model K .modular) (z : Site → P.X),
        (∀ t ∈ F, (d*J:ℕ) * P.value t.2 (z ∘ t.1.point) ≤ G.prices (t.1.move point) t.2 + δ) →
        (∀ p ∈ E, |(d*J:ℕ) * dist (z p.1) (z p.2) - dist (point p.1) (point p.2)| ≤ δ) →
        G.prices (C.move point) T - η ≤ J * P.value T (z ∘ enlarge d ∘ C.point) := by
  obtain ⟨d,F,E,δ,hd',hδ,h⟩ := lattice_lower G hw hd hm C T hη
  refine ⟨d,F,E,δ,hd',hδ,fun J P z ht he => ?_⟩
  have hpos : 0 < (d:ℝ) := Nat.cast_pos.mpr hd'
  have hb : δ ≤ (d:ℝ)*δ := le_mul_of_one_le_left hδ.le (Nat.one_le_cast.mpr hd')
  let V (D : Config Site) := (J:ℝ) * P.W (D.move z)
  let H : ModularFamily K V := (P.family.pull z).scale J
  have hp (D : Config Site) (x : Tensor D.leg K) :
      H.prices D x = J * P.value x (z ∘ D.point) := mul_assoc _ _ _
  refine (h V H ?_ ?_).trans_eq (hp (C.move (enlarge d)) T)
  · intro t htf
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (P.nonneg _), ?_⟩
    have hprice : G.prices (t.1.move (atScale d)) t.2 = (d:ℝ)⁻¹ * G.prices (t.1.move point) t.2 :=
      hdil _ (inv_nonneg.mpr hpos.le) (t.1.move point) t.2
    rw [hp, hprice]
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_add, mul_inv_cancel_left₀ hpos.ne', ← mul_assoc, ← Nat.cast_mul]
    exact (ht t htf).trans (add_le_add_right hb _)
  intro p hpe
  simp only [V, Config.move_pair, P.pair_eq, dist_atScale]
  apply le_of_mul_le_mul_left _ hpos
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, mul_sub, mul_div_cancel₀ _ hpos.ne',
    ← mul_assoc, ← Nat.cast_mul]
  exact (he p hpe).trans hb

end
end ZilberPink.Spectrum.Micro

/-!
## Lower bound for a sum over tile origins

In this discrete adaptation of §A4 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, a refinement of the hidden grid supplies the finite
tests of minimality. Synchronized averaging transfers a sum over
good fine origins back to the original grid.
-/

namespace ZilberPink.Spectrum.Micro
open Square Smoothing Filter
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nontrivial κ]
  {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}

private theorem fine_error {G : ModularFamily K W} {P : Model K .modular}
    {F : Finset (Test K)} {a : ℂ → P.X} {d k : ℕ} (hd : 0 < d) (g : Scaffold.Grid k → P.X)
    {δ : ℝ} (hc : Close G P F a δ) (hδ : 2 / (Scaffold.size k:ℝ) ≤ δ)
    (he : ∑ p, dist (g p) (a (Scaffold.location p)) ≤ δ*(Scaffold.size k:ℝ)^2) :
    ∑ x ∈ grid (d*Scaffold.size k), dist (g (Scaffold.toGrid k (coarse d x))) (a (atScale (d*Scaffold.size k) x))
      ≤ 9*δ*((d*Scaffold.size k:ℕ):ℝ)^2 := by
  let J := Scaffold.size k
  have hp : 0 < J := by unfold J Scaffold.size; positivity
  have hn : (1:ℝ) ≤ (d*J:ℕ) := Nat.one_le_cast.mpr (Nat.mul_pos hd hp)
  have ha (x) (hx : x ∈ Scaffold.square) (y) (hy : y ∈ Scaffold.square) :
      dist (a x) (a y) ≤ dist x y + δ := by
    have h := hc.pair x (square_subset_box hx) y (square_subset_box hy)
    linarith only [(abs_le.mp h).2]
  have h := coarse_error hd J (fun x => g (Scaffold.toGrid k x)) a ha
  rw [sum_reference k (fun x y => dist (g x) (a y))] at h
  have hb : ((d*J:ℕ)+1:ℝ)^2 ≤ 4*((d*J:ℕ):ℝ)^2 := by
    nlinarith only [hn, sq_nonneg (((d*J:ℕ):ℝ)-1)]
  have hδ' : 0 ≤ δ := le_trans (by positivity) hδ
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left he (sq_nonneg _))
    (mul_le_mul hb (add_le_add_left hδ δ) (by positivity) (by positivity))).trans_eq ?_)
  push_cast
  ring

private theorem coarse_total (P : Model K .modular) (b : κ → Site) (T : Tensor κ K)
    {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → Site) {d k l m : ℕ} [NeZero l] (hd : 0 < d)
    (g : Scaffold.Grid k → P.X) (A : Finset Site)
    (h : ∀ x ∈ A, ∀ t : Param ι l, coarse d (x + offset v t) ∈ Scaffold.origins m k) :
    ∑ x ∈ A, P.value T (fun i => smooth P.busemann P.along v l
        ((g ∘ Scaffold.toGrid k) ∘ coarse d) (x + enlarge d (b i))) ≤
      (d:ℝ)^2 * ∑ x : Scaffold.origins m k, P.value T (fun i => g (Scaffold.toGrid k (x.val + b i))) := by
  have hP (x y z : κ → P.X) (hs : ∀ i, Curvature.Splits (1/2) (x i) (y i) (z i)) :
      P.value T z ≤ (P.value T x + P.value T y)/2 := by
    have h' := P.family.joint_convex P.nonneg (1/2) (by norm_num) (by norm_num) T x y z
      (fun i => by simpa only [P.pair_eq] using (hs i).1) (fun i => by simpa only [P.pair_eq] using (hs i).2)
    unfold Model.value
    linarith only [h']
  have ht := coarse_price hd P.busemann P.along v l b (P.value T)
    (P.family.continuous_price P.nonneg P.pair_eq T) hP A (Scaffold.origins m k)
    (g ∘ Scaffold.toGrid k) (fun _ _ => P.value_nonneg T _) h
  rw [← Finset.sum_coe_sort (Scaffold.origins m k)] at ht
  exact ht

private theorem lower_count {H η θ : ℝ} (he : 0 < η) (ht : 0 < θ)
    (hθ : θ ≤ η / (4*(|H|+1))) {d J : ℕ} (hd : 0 < d) (hj : 0 < J)
    {A : Finset Site} (hc : (1-2*θ) * ((d*J:ℕ):ℝ)^2 ≤ A.card)
    {p : Site → ℝ} (hp : ∀ x ∈ A, H-η/2 ≤ J*p x) {B : ℝ} (hb : 0 ≤ B)
    (hu : ∑ x ∈ A, p x ≤ (d:ℝ)^2 * B) : J*(H-η) ≤ B := by
  by_cases h : H ≤ η
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h)).trans hb
  have hh : 0 ≤ H-η/2 := by linarith
  have h₁ : H-η ≤ (1-2*θ)*(H-η/2) := by
    have hs := (le_div_iff₀ (by positivity)).mp hθ
    linarith only [hs, mul_le_mul_of_nonneg_left (le_abs_self H) ht.le, mul_nonneg ht.le he.le, ht]
  have h₂ := Finset.sum_le_sum hp
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h₂
  have hf : ((d*J:ℕ):ℝ)^2 * (H-η) ≤ J * ((d:ℝ)^2 * B) := calc
    _ ≤ ((d*J:ℕ):ℝ)^2 * ((1-2*θ)*(H-η/2)) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    _ = ((1-2*θ)*((d*J:ℕ):ℝ)^2) * (H-η/2) := by ring
    _ ≤ A.card * (H-η/2) := mul_le_mul_of_nonneg_right hc hh
    _ ≤ _ := h₂.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < J*(d:ℝ)^2 by positivity)
  rw [Nat.cast_mul] at hf
  linarith only [hf]

variable (G : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
  (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)
  (hm : G.IsMinimal)

include hw hd hdil hm in
/-- The retained tests and tolerance are fixed before the grid size,
the modular spectral space, the anchors and the hidden placement. -/
theorem lower_sum (b : κ → Site) (m : ℕ) (T : Tensor κ K) {η : ℝ} (hη : 0 < η) :
    ∃ (F : Finset (Test K)) (δ : ℝ), 0 < δ ∧ ∀ᶠ k : ℕ in atTop,
      ∀ (P : Model K .modular) (a : ℂ → P.X), Close G P F a δ →
      ∀ g : Scaffold.Grid k → P.X, (∑ p, dist (g p) (a (Scaffold.location p))) ≤ δ*(Scaffold.size k:ℝ)^2 →
        (Scaffold.size k:ℝ) * (G.prices (Config.of (point ∘ b)) T - η) ≤
          ∑ x : Scaffold.origins m k, P.value T (fun i => g (Scaffold.toGrid k (x.val + b i))) := by
  let H := G.prices (Config.of (point ∘ b)) T
  obtain ⟨d,F,E,ε,hpos,hε,htest⟩ := lower_test G hw hd hdil hm (Config.of b) T (half_pos hη)
  let θ := min ε (η / (4*(|H|+1)))
  have hθ : 0 < θ := lt_min hε (by positivity)
  obtain ⟨r,hr,hdom⟩ := lower_domain hθ
  let I := directions F E
  let v (i : I) := i.val.2
  obtain ⟨ρ,ξ,_,hρ,_,hξ,hsm⟩ := smooth_values G hw hd hdil F E I (fun _ h => h) hr hθ
  let δ := ξ/9
  have hδ : 0 < δ := by positivity
  have hδ' : δ ≤ ξ := by unfold δ; linarith only [hξ]
  have hJ : Tendsto (fun k => (Scaffold.size k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Scaffold.tendsto_size
  have hN : Tendsto (fun k => d*Scaffold.size k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ hpos) Scaffold.tendsto_size
  refine ⟨F,δ,hδ,?_⟩
  filter_upwards [hN.eventually hdom, hN.eventually hsm,
    hJ.eventually (eventually_ge_atTop (m/r)), hJ.eventually (eventually_ge_atTop (2/δ))] with k hs hl hm' hk
  intro P a hc g he
  let J := Scaffold.size k
  let N := d*J
  have hj : 0 < J := by unfold J Scaffold.size; positivity
  have hmargin : (m:ℝ) ≤ r*J := by rw [mul_comm]; exact (div_le_iff₀ hr).mp hm'
  have hsmall : 2/(J:ℝ) ≤ δ := by rw [div_le_iff₀ (Nat.cast_pos.mpr hj),mul_comm]; exact (div_le_iff₀ hδ).mp hk
  let f := (g ∘ Scaffold.toGrid k) ∘ coarse d
  have herr : (∑ x ∈ grid N, dist (f x) (a (atScale N x))) ≤ ξ*(N:ℝ)^2 :=
    (fine_error hpos g hc hsmall he).trans_eq (by unfold δ; ring)
  obtain ⟨S,D,hmany,hsize,hSD,hDO⟩ := hs
  obtain ⟨l,hl,hscale,hvals⟩ := hl
  letI := hl
  let y := smooth P.busemann P.along v l f
  obtain ⟨_,_,_,A,hAS,hcard,hgood⟩ := hvals S D (grid N) hsize hSD hDO
    (fun _ hx => square_subset_box (grid_square hx)) .modular P a (hc.mono (fun _ h => h) hδ') f herr
  have hcount : (1-2*θ)*(N:ℝ)^2 ≤ A.card := by linarith only [hmany,hcard]
  let price x := P.value T (fun i => y (x + enlarge d (b i)))
  have hp (x : Site) (hx : x ∈ A) : H-η/2 ≤ J * price x := by
    obtain ⟨hp,hq⟩ := hgood x hx
    have ht : θ ≤ ε := min_le_left _ _
    exact htest J P (fun t => y (x+t)) (fun t hu => (hp t hu).trans (add_le_add_right ht _))
      (fun t hu => (hq t hu).trans ht)
  have hmap (x : Site) (hx : x ∈ A) (t : Param ↥I l) : coarse d (x + offset v t) ∈ Scaffold.origins m k := by
    refine hDO.coarse_origin hpos hmargin (hSD x (hAS hx) _ ?_)
    exact (hscale.offset_bound t).1.trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
  exact lower_count hη hθ (min_le_right _ _) hpos hj hcount hp
    (Finset.sum_nonneg fun _ _ => P.value_nonneg T _) (coarse_total P b T v hpos g A hmap)

end
end ZilberPink.Spectrum.Micro

/-!
## Lower comparison at every modular extension

The widths and the distances in the proof use the scale of the
retained list. The assumption on all the translated tile values
only needs to cover placements close to the anchors in mean.
-/

namespace ZilberPink.Spectrum.Square
open Tensor Filter ModularFamily
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ} {G : ModularFamily K W}
    {U : Finset (PriceTest ℂ K)} {ε : ℝ} (A : Mesh G U ε)

variable {H δ : ℝ} (B : Budget H δ) (m : ℕ) (v : κ → Micro.Site) (T : Raw κ K)
    (D : Finset (Micro.Test K)) (hD : ∀ t ∈ D, asPlane t ∈ U) (he : ε ≤ B.ξ)
    {k : ℕ}

private theorem scale_width {ι : Type} [DecidableEq ι] (a : Scaffold.Anchor ι k)
    (w : Finset (Scaffold.Sites ι k) → ℝ) (r : ℝ) :
    ∑ l, Scaffold.lineWidth a (fun s => r*w s) l = r * ∑ l, Scaffold.lineWidth a w l := by
  simp only [Scaffold.lineWidth,Finset.mul_sum]

include hD he in
theorem lower (ht : ofRaw T ≠ 0) (hk : (k:ℝ)+2 ≤ B.η^2*(Scaffold.size k+1))
    (hmean : ∀ (P : Model K .modular) (a : ℂ → P.X), Close G P D a δ → ∀ g : Scaffold.Grid k → P.X,
      (∑ y, dist (g y) (a (Scaffold.location y))) ≤ δ*(Scaffold.size k:ℝ)^2 →
      (Scaffold.size k:ℝ)*(H-1/2) ≤ ∑ x : Scaffold.origins m k,
        P.value (ofRaw T) (fun i => g (Scaffold.toGrid k (x.val + v i))))
    (F : Tensor (Scaffold.Sites A.C.leg k) K →+* ℝ) (hF : MonotoneMap blocked F)
    (p : MeshPoint A.C K) (hp : p ∈ A.U) {b : ℝ} (hb : 0 < b)
    (hagree : ∀ x, Real.log (F (place Sum.inl x)) = b*Real.log (p.val x)) :
    b * Scaffold.size k * (2*Real.log B.q+H-1) ≤
      W A.C * Real.log (F (Scaffold.family (Scaffold.anchors A.anchor k) B.q m v T).total) := by
  classical
  let S := Scaffold.family (Scaffold.anchors A.anchor k) B.q m v T
  let r := W A.C / b
  have hr : 0 < r := div_pos A.positive hb
  have hr' : r*b = W A.C := div_mul_cancel₀ _ hb.ne'
  have hm : MonotoneMap (· ≤ ·) F := fun _ _ h => hF _ _ (blocked_of_le h)
  obtain ⟨P,z,hP,hf,hd⟩ := Model.realizes (mode := .modular) F hF hr
  have heval (x) : P.value x z = r * Real.log (F x) := by
    rw [Model.value,SpectralFamily.prices,hP,hf]
  let y : A.C.leg → P.X := z ∘ Sum.inl
  let a := y ∘ A.anchor
  have hc : Close G P D a B.ξ := by
    refine (MeshOn.close A hD hp y ?_).mono (by rfl) he
    intro x
    rw [show y = z ∘ Sum.inl from rfl,P.placed,heval,hagree,← mul_assoc,hr']
  have ha : Scaffold.Approx a B.ξ := fun _ hx _ hy =>
    hc.pair _ (square_subset_box hx) _ (square_subset_box hy)
  have hz : Scaffold.Anchored (Scaffold.anchors A.anchor k) z a B.ξ := by
    intro l u
    simpa only [Scaffold.anchors,a,y,Function.comp_apply,dist_self] using B.pos.le
  let w s := r * width F s
  have hw (s i j) (hi : i ∈ s) (hj : j ∈ s) : dist (z i) (z j) ≤ w s := by
    rw [hd]
    exact mul_le_mul_of_nonneg_left (dist_le_width F hm hi hj) hr.le
  let t := ∑ l, Scaffold.lineWidth (Scaffold.anchors A.anchor k) w l
  let cost (x : Scaffold.origins m k) := P.value (ofRaw T) (z ∘ S.hidden x)
  have hl : 2*(Scaffold.size k+1)*(1-3*B.ξ) ≤ t :=
    (Scaffold.separation_lower (Scaffold.anchors A.anchor k) z a ha hz).trans
      (Finset.sum_le_sum fun l _ => (Scaffold.line_bounds (Scaffold.anchors A.anchor k) w z hw l).1)
  have hj : 1 ≤ (Scaffold.size k:ℝ) := by exact_mod_cast Scaffold.size_pos k
  have hsum : (Scaffold.size k:ℝ)*(2*Real.log B.q+H-1) ≤ t*Real.log B.q + ∑ x, cost x := by
    refine B.lower hj hl (Finset.sum_nonneg fun _ _ => P.value_nonneg _ _) fun ht' => ?_
    apply hmean P a (hc.mono (by rfl) B.anchor) (z ∘ Sum.inr)
    exact (Scaffold.mean_distance (Scaffold.anchors A.anchor k) z a w hw P.cat0 B.eta_pos B.eta_one
      (fun _ hx _ hy => (ha _ hx _ hy).trans B.small)
      (fun l u => (hz l u).trans B.small) hk ht').trans (B.mean hj)
  have ht' : t*Real.log B.q + ∑ x, cost x = r * Real.log (F S.total) := by
    rw [Scaffold.total_price _ _ _ _ _ B.label_pos ht F hm]
    dsimp only [t,w,cost]
    rw [scale_width,mul_add,mul_assoc]
    simp only [P.placed,heval,Finset.mul_sum,S]
  calc
    _ ≤ b * (t*Real.log B.q + ∑ x, cost x) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum hb.le
    _ = _ := by rw [ht',← mul_assoc,mul_comm b r,hr']

end
end ZilberPink.Spectrum.Square
