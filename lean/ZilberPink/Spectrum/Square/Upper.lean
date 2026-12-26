import ZilberPink.Spectrum.Square.Grid
import ZilberPink.Spectrum.Square.Prices

/-!
# Lifting ordinary prices to the square grid

The retained positions determine the scale on all sites. Short
steps in the two axis directions and small endpoint jumps pay
for every shared label in the scaffold.
-/

namespace ZilberPink.Spectrum.Scaffold
open Square Tensor
noncomputable section
variable {ι κ : Type} {K : Type*} {k : ℕ}

def axis (b : Bool) : Micro.Site := if b then (0,1) else (1,0)

@[simp] theorem axis_norm (b : Bool) : ‖Micro.point (axis b)‖ = 1 := by
  cases b <;> simp [Micro.point,axis,Complex.norm_def,Complex.normSq_apply]

theorem point_succ (l : Line k) (i : Fin (size k)) :
    toLattice (point l i.succ) = toLattice (point l i.castSucc) + axis l.1 := by
  obtain ⟨b,j⟩ := l
  cases b <;> simp [toLattice,point,axis]

def placedGrid {X : Type*} (f : ι → X) (g : Micro.Site → X) (k : ℕ) : Sites ι k → X :=
  Sum.elim f (g ∘ toLattice)

variable [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Field K] [NumberField K] {mode : OrderKind} (P : Model K mode)

theorem width_value [Fintype κ] [DecidableEq κ] [Nontrivial κ] (z : ι → P.X) (r : κ → ι) :
    P.value (2 : Tensor κ K) (z ∘ r) =
      (P.W (Config.of z) * width (P.family.eval (Config.of z)) (Finset.univ.image r)) * Real.log 2 := by
  let C := Config.of z
  rw [P.placed]
  have h := place_nat r (P.family.eval C) (fun _ _ h => P.family.mono C _ _ (mode.of_le h)) (by decide : 0 < 2)
  change P.W C * Real.log (P.family.eval C (place r (2:ℕ))) = _
  rw [h,Nat.cast_ofNat,mul_assoc]

theorem weight_pos (f : ι → P.X) (g : Micro.Site → P.X)
    (hf : 0 < P.value (2 : Tensor ι K) f) : 0 < P.W (Config.of (placedGrid f g k)) := by
  refine lt_of_le_of_ne (P.nonneg _) ?_
  intro h
  have he := P.placed (2 : Tensor ι K) Sum.inl (placedGrid f g k)
  change P.value (2 : Tensor ι K) f = P.W (Config.of (placedGrid f g k)) * _ at he
  rw [← h,zero_mul] at he
  exact hf.ne' he

private theorem line_cost (a : ℂ → ι) (f : ι → P.X) (g : Micro.Site → P.X) {η : ℝ}
    (hnear : ∀ x ∈ origins 0 k, dist (g x) (f (a (Micro.atScale (size k) x))) ≤ η)
    (hstep : ∀ x ∈ origins 0 k, ∀ b, size k * dist (g x) (g (x+axis b)) ≤ 1+η) (l : Line k) :
    P.W (Config.of (placedGrid f g k)) *
      lineWidth (anchors a k) (width (P.family.eval (Config.of (placedGrid f g k)))) l ≤ 1+3*η := by
  let z := placedGrid f g k
  let C := Config.of z
  let F := P.family.eval C
  have hm : MonotoneMap (· ≤ ·) F := fun _ _ h => P.family.mono C _ _ (mode.of_le h)
  have he i j : P.W C * wireDist F i j = dist (z i) (z j) := by
    rw [P.dist_eq,wireDist,←mul_div_assoc]; rfl
  refine (mul_le_mul_of_nonneg_left (width_le_length (anchors a k) (width F) (wireDist F)
      (width_singleton F) (width_insert F hm) l) (P.nonneg C)).trans ?_
  rw [lineLength,mul_add,Finset.mul_sum,Finset.mul_sum]
  simp only [he]
  have hh (i : Fin (size k)) : dist (z (.inr (point l i.castSucc))) (z (.inr (point l i.succ))) ≤
      (1+η)/(size k:ℝ) := by
    change dist (g (toLattice (point l i.castSucc))) (g (toLattice (point l i.succ))) ≤ _
    rw [point_succ,le_div_iff₀ (Nat.cast_pos.mpr (size_pos k)),mul_comm]
    exact hstep _ (toLattice_mem _) _
  have hj b : dist (z (.inl (anchors a k l b))) (z (.inr (point l (endpoint k b)))) ≤ η := by
    change dist (f (a (location _))) (g _) ≤ _
    rw [dist_comm,location_eq]
    exact hnear _ (toLattice_mem _)
  refine (add_le_add (Finset.sum_le_sum (fun i _ => hh i)) (Finset.sum_le_sum (fun b _ => hj b))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (size_pos k).ne' : (size k:ℝ) ≠ 0)]
  linarith

theorem scaffold_cost (a : ℂ → ι) (f : ι → P.X) (g : Micro.Site → P.X) {q : ℕ} {η : ℝ}
    (hq : 0 < q) (hη : 0 ≤ η) (hsmall : 24*η*Real.log q ≤ 1) (hbig : 4*Real.log q ≤ size k)
    (hnear : ∀ x ∈ origins 0 k, dist (g x) (f (a (Micro.atScale (size k) x))) ≤ η)
    (hstep : ∀ x ∈ origins 0 k, ∀ b, size k * dist (g x) (g (x+axis b)) ≤ 1+η) :
    P.value (ofRaw (raw (anchors a k) K q)) (placedGrid f g k) ≤ (2*Real.log q+1)*size k := by
  let C := Config.of (placedGrid f g k)
  let F := P.family.eval C
  have hm : MonotoneMap (· ≤ ·) F := fun _ _ h => P.family.mono C _ _ (mode.of_le h)
  change P.W C * Real.log (F _) ≤ _
  rw [price _ _ _ hq F hm, ← mul_assoc,Finset.mul_sum]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun l _ => line_cost P a f g hnear hstep l)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
  have hl := Real.log_natCast_nonneg q
  refine (mul_le_mul_of_nonneg_right h hl).trans ?_
  have hs := mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr (size_pos k) : (1:ℝ) ≤ size k) (mul_nonneg hη hl)
  linarith only [hs,hbig,mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) (size k))]

variable [Fintype κ] [DecidableEq κ] [Nontrivial κ]

/-- Uniform elementary bound, also at origins where the refined price estimate fails. -/
theorem bounded_values (b : κ → Micro.Site) (s : Finset (Tensor κ K)) :
    ∃ H : ℝ, 0 < H ∧ ∀ (P : Model K .ordinary) (k : ℕ) (p : P.X) (f : κ → P.X),
      (∀ i, (size k:ℝ) * dist (f i) p ≤ ‖Micro.point (b i)‖+1) →
      ∀ x ∈ s, (size k:ℝ) * P.value x f ≤ H := by
  choose B hB hb using fun x : s => Model.exists_lip K κ x.val
  obtain ⟨C,hC⟩ := Finite.exists_le B
  let D := 1 + ∑ i, ‖Micro.point (b i)‖
  have hD : 0 < D := by unfold D; positivity
  refine ⟨max C 1 * D,by positivity,fun P k p f hf x hx => ?_⟩
  have hn : (0:ℝ) < size k := Nat.cast_pos.mpr (size_pos k)
  have hd i : dist (f i) p ≤ D / size k := by
    apply (le_div_iff₀ hn).mpr
    have h : ‖Micro.point (b i)‖ ≤ ∑ j, ‖Micro.point (b j)‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (Micro.point (b j))) (Finset.mem_univ i)
    unfold D
    linarith only [hf i,h]
  have h := hb ⟨x,hx⟩ _ P f (fun _ => p) _ (div_nonneg hD.le hn.le) hd
  rw [P.value_const,sub_zero,← mul_div_assoc,le_div_iff₀ hn] at h
  rw [abs_of_nonneg (P.value_nonneg x f),mul_comm (P.value x f)] at h
  exact h.trans
    (mul_le_mul_of_nonneg_right ((hC _).trans (le_max_left _ _)) hD.le)

variable (P : Model K .ordinary) (a : Anchor ι k) (q m : ℕ) (b : κ → Micro.Site) (T : Raw κ K)

theorem upper_of_model (hb : ∀ i, ‖b i‖ ≤ (m:ℝ)) (p : Points ι K) (W d E Z : ℝ) (hW : 0 < W)
    (f : ι → P.X) (g : Micro.Site → P.X) (e z : T.Index → K) (u : ↥(origins m k) → ℝ)
    (hf : ∀ x, P.value x f = W * Real.log (p.val x))
    (ha : P.value (ofRaw (raw a K q)) (placedGrid f g k) ≤ (2*Real.log q+1)*size k)
    (hd : ∀ x : origins m k, size k * P.value (2 : Tensor κ K) (fun i => g (x.val+b i)) ≤ d*Real.log 2)
    (hu : ∑ x, u x ≤ ((origins m k).card:ℝ))
    (he : ∀ x : origins m k, size k * P.value (ofRaw {T with val := e}) (fun i => g (x.val+b i)) ≤ E + u x)
    (hz : ∀ x : origins m k, size k * P.value (ofRaw {T with val := z}) (fun i => g (x.val+b i)) ≤ Z + u x) :
    Nonempty ((family a q m b T).Upper e z (size k) p W (Real.log q) d E Z) := by
  let S := family a q m b T
  let y := placedGrid f g k
  let C := Config.of y
  have hv : 0 < P.value (2 : Tensor ι K) f := by
    obtain ⟨F,_,hF⟩ := p.property
    rw [hf,← hF,map_ofNat]
    exact mul_pos hW (Real.log_pos one_lt_two)
  have hh (x : origins m k) : y ∘ S.hidden x = fun i => g (x.val+b i) := by
    funext i
    exact congrArg g (toLattice_toGrid (shift_mem x.property (hb i)))
  have hval (x : origins m k) (v : Tensor κ K) :
      P.W C * Real.log (P.family.eval C (place (S.hidden x) v)) = P.value v (fun i => g (x.val+b i)) := by
    rw [← hh x,P.placed]
    rfl
  refine ⟨⟨P.family.eval C,P.family.mono C,P.W C,weight_pos P f g hv,?_,ha,?_,u,?_,?_,?_⟩⟩
  · intro v
    exact (P.placed v S.retained y).symm.trans (hf v)
  · intro x
    apply le_of_mul_le_mul_right _ (Real.log_pos one_lt_two)
    have h := hd x
    rw [← hh x,width_value,←mul_assoc] at h
    exact h
  · simpa only [Fintype.card_coe] using hu
  · intro x _
    rw [hval]
    exact he x
  intro x _
  rw [hval]
  exact hz x

end
end ZilberPink.Spectrum.Scaffold

/-!
## Upper spectral estimate for the square

The width allowance depends on the tile positions alone. For a
finite list of alternatives, smooth the retained placement using
their directions and the two coordinate axes. At exceptional
origins pay the elementary transport bound instead.
-/

namespace ZilberPink.Spectrum.Scaffold
open Square Filter Tensor ModularFamily Micro
noncomputable section

private theorem error_budget {A U V : Finset Micro.Site} (ha : A ⊆ U) (hv : V ⊆ U)
    {J H η : ℝ} (hH : 0 ≤ H) (hη : 0 ≤ η) (hsmall : η*(1+2*H) ≤ 1)
    (hA : J^2/2 ≤ A.card) (hV : (U.card:ℝ)-V.card ≤ η*J^2) :
    ∑ x : A, (η + if x.val ∈ V then 0 else H) ≤ (A.card:ℝ) := by
  have hsize : ((A \ V).card:ℝ) ≤ η*(2*A.card) := calc
    _ ≤ ((U \ V).card:ℝ) := Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset_sdiff_left V ha))
    _ = (U.card:ℝ)-V.card := by rw [Finset.card_sdiff_of_subset hv,Nat.cast_sub (Finset.card_le_card hv)]
    _ ≤ _ := hV.trans (mul_le_mul_of_nonneg_left (by linarith only [hA]) hη)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    Finset.sum_coe_sort A (fun x => if x ∈ V then 0 else H)]
  simp only [Finset.sum_ite,Finset.sum_const_zero,zero_add,← Finset.sdiff_eq_filter,Finset.sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hsize hH,
    mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α:=ℝ) A.card)]

private theorem tolerance (q : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 24*η*Real.log q ≤ 1 ∧ η*(1+2*L) ≤ 1 := by
  let D := 1+2*L+24*Real.log q
  have hq := Real.log_natCast_nonneg q
  have h : 1 ≤ D := by unfold D; linarith only [hL,hq]
  let η := D⁻¹
  have hη : 0 < η := inv_pos.mpr (zero_lt_one.trans_le h)
  have he : η * (1+2*L+24*Real.log q) = 1 := inv_mul_cancel₀ (zero_lt_one.trans_le h).ne'
  exact ⟨η,hη,inv_le_one_of_one_le₀ h,by linarith only [he,hη,mul_pos hη hL],
    by linarith only [he,mul_nonneg hη.le hq]⟩

variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
    (G : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
    (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nontrivial κ]

private theorem prices_nonneg (C : Config ℂ) (x : Tensor C.leg K) (hc : 0 ≤ W C) :
    0 ≤ G.prices C x :=
  mul_nonneg hc (Tensor.log_nonneg _ (fun _ _ h => G.mono C _ _ (blocked_of_le h)) x)

include hw hd hdil

/-- First choose a width bound from the positions alone. Then choose
the finite tests and tolerance before fixing the retained mesh. -/
theorem upper (b : κ → Micro.Site) (m : ℕ) (hb : ∀ i, ‖b i‖ ≤ (m:ℝ)) :
    ∃ d : ℝ, 1 ≤ d ∧ ∀ (T : Raw κ K) {Ω : Type*} [Fintype Ω] (e z : Ω → T.Index → K)
      (q : ℕ), 0 < q → ∃ (S : Finset (Micro.Test K)) (δ : ℝ), 0 < δ ∧
      ∀ {U : Finset (PriceTest ℂ K)} {δ' : ℝ} (A : Mesh G U δ'),
        (∀ t ∈ S, asPlane t ∈ U) → δ' ≤ δ →
        ∀ᶠ k : ℕ in atTop, ∀ v p, p ∈ A.U →
          let C := Config.of (Micro.point ∘ b)
          Nonempty ((family (anchors A.anchor k) q m b T).Upper (e v) (z v) (size k) p (W A.C)
            (Real.log q) d (Scaled.tilePrice (G.eval C) (W C) {T with val := e v})
              (Scaled.tilePrice (G.eval C) (W C) {T with val := z v})) := by
  classical
  obtain ⟨L,hL,hwidth⟩ := bounded_values b ({2} : Finset (Tensor κ K))
  let d := max 1 (L / Real.log 2)
  have hL' : L ≤ d * Real.log 2 := (div_le_iff₀ (Real.log_pos one_lt_two)).mp (le_max_right _ _)
  refine ⟨d,le_max_left _ _,?_⟩
  intro T Ω _ e z q hq
  let E v := ofRaw {T with val := e v}
  let Z v := ofRaw {T with val := z v}
  let s := insert 2 (Finset.univ.image E ∪ Finset.univ.image Z)
  let t (x : Tensor κ K) : Micro.Test K := ⟨Config.of b,x⟩
  let S := s.image t
  let I := directions S ∅ ∪ Finset.univ.image (fun v : Bool => (0,axis v))
  have hi : directions S ∅ ⊆ I := Finset.subset_union_left
  have hdir (i : κ) : (0,b i) ∈ I := hi (mem_direction (Finset.mem_image_of_mem t (Finset.mem_insert_self _ _)) ∅ i)
  have haxis (v : Bool) : (0,axis v) ∈ I := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  obtain ⟨H,hH,hbound⟩ := bounded_values b s
  obtain ⟨η,hη,hη',hq',hH'⟩ := tolerance q hH
  obtain ⟨_,δ,_,_,_,hδ,hs⟩ := smooth_values G hw hd hdil S ∅ I hi (show (0:ℝ) < 1/4 by norm_num) hη
  refine ⟨S,δ,hδ,fun {U δ'} A hU hδ' => ?_⟩
  have hg : ∀ᶠ k : ℕ in atTop, 4*Real.log q ≤ size k :=
    (tendsto_natCast_atTop_atTop.comp tendsto_size).eventually (eventually_ge_atTop _)
  filter_upwards [tendsto_size.eventually hs,tendsto_size.eventually (eventually_ge_atTop 2),hg,
    count_estimates m 0 1 le_rfl] with k hk hk' hbig hcard v p hp
  let J := size k
  let Y := Smoothing.grid J
  obtain ⟨D,O,hyD,hDO,hsize,hbox⟩ := Smoothing.upper_domain J hk'
  have hY : Y = origins 0 k := Smoothing.grid_origins k
  have hy : origins m k ⊆ Y := by
    intro x hx
    rw [hY]
    simpa only [add_zero] using shift_mem hx (y:=0) (by simp)
  have hy' : Y ⊆ D := hyD.subset (by norm_num)
  obtain ⟨F,hF,heq⟩ := p.property
  obtain ⟨P,f,hf⟩ := Model.realize (mode:=.ordinary) (W A.C) A.positive F hF
  have hf' x : P.value x f = W A.C * Real.log (p.val x) := (hf x).trans (by rw [←heq])
  let a := f ∘ A.anchor
  have hclose : Close G P S a δ := (A.close hU hp f hf').mono (Finset.Subset.refl _) hδ'
  obtain ⟨l,hl,_,hsmooth⟩ := hk
  letI := hl
  let g := Smoothing.smooth P.busemann P.along (fun i : I => i.val.2) l (a ∘ atScale J)
  obtain ⟨hnear,hstep,_,V,hV,hcnt,hval⟩ := hsmooth Y D O hsize hyD hDO hbox .ordinary P a hclose
    (a ∘ atScale J) (by simp only [Function.comp_apply,J,dist_self,Finset.sum_const_zero]; positivity)
  have hcost := scaffold_cost P A.anchor f g hq hη.le hq' hbig
    (fun x hx => hnear x (hy' (hY.symm ▸ hx))) (fun x hx u => by
      have hh := hstep x (hy' (hY.symm ▸ hx)) ⟨_,haxis u⟩
      change J * dist (g x) (g (x+axis u)) ≤ ‖Micro.point (axis u)‖+η at hh
      rwa [axis_norm] at hh)
  have hmove (x : origins m k) (i : κ) :
      J * dist (g (x.val+b i)) (g x.val) ≤ ‖Micro.point (b i)‖+1 := by
    rw [dist_comm]
    exact (hstep x.val (hy' (hy x.property)) ⟨_,hdir i⟩).trans (add_le_add_right hη' _)
  let u (x : origins m k) := η + if x.val ∈ V then 0 else H
  have hu : ∑ x, u x ≤ ((origins m k).card:ℝ) := error_budget hy hV hH.le hη.le hH' hcard.1 hcnt
  let C := Config.of (Micro.point ∘ b)
  have hpay (X : Tensor κ K) (hX : X ∈ s) (x : origins m k) :
      J * P.value X (fun i => g (x.val+b i)) ≤ G.prices C X + u x := by
    by_cases hx : x.val ∈ V
    · rw [show u x = η by simp [u,hx]]
      exact (hval x.val hx).1 (t X) (Finset.mem_image_of_mem t hX)
    have hr := hbound P k _ _ (hmove x) X hX
    rw [show u x = η+H by simp [u,hx]]
    exact hr.trans (by linarith only [hη,prices_nonneg G C X (hw C)])
  apply upper_of_model P _ q m b T hb p _ _ _ _ A.positive f g _ _ u hf' hcost
    (fun x => (hwidth P k _ _ (hmove x) 2 (Finset.mem_singleton_self _)).trans hL') hu
  · exact hpay (E v) (by simp [s])
  exact hpay (Z v) (by simp [s])

end
end ZilberPink.Spectrum.Scaffold
