import Mathlib.Data.Int.Interval
import ZilberPink.Spectrum.Square.Coarsening
import ZilberPink.Spectrum.Square.Estimates

/-!
# Hidden coordinates and tile origins

A fixed margin leaves room for every offset of the tile. Clipping
is used to define a map on the whole lattice and has no effect
on the grid or the translated tile coordinates considered here.
-/

namespace ZilberPink.Spectrum.Scaffold
open Filter
open scoped Topology
noncomputable section

def origins (m k : ℕ) : Finset Micro.Site :=
  let s := Finset.Icc (m:ℤ) ((size k:ℤ)-m)
  s ×ˢ s

variable {m k : ℕ} {x y : Micro.Site}

theorem mem_origins :
    x ∈ origins m k ↔ ((m:ℤ) ≤ x.1 ∧ x.1 ≤ (size k:ℤ)-m) ∧ ((m:ℤ) ≤ x.2 ∧ x.2 ≤ (size k:ℤ)-m) := by
  simp only [origins,Finset.mem_product,Finset.mem_Icc]

theorem shift_mem (hx : x ∈ origins m k) (hy : ‖y‖ ≤ (m:ℝ)) : x+y ∈ origins 0 k := by
  have h (z : ℤ) (hz : ‖z‖ ≤ (m:ℝ)) : -(m:ℤ) ≤ z ∧ z ≤ m := by
    rw [Int.norm_eq_abs,abs_le] at hz
    exact_mod_cast hz
  obtain ⟨ha,hb⟩ := norm_prod_le_iff.mp hy
  obtain ⟨ha,ha'⟩ := h y.1 ha
  obtain ⟨hb,hb'⟩ := h y.2 hb
  rw [mem_origins] at hx ⊢
  simp only [Prod.fst_add,Prod.snd_add,Int.natCast_zero,sub_zero]
  omega

private def clip (k : ℕ) (u : ℤ) : Coord k := ⟨min u.toNat (size k), by omega⟩

def toGrid (k : ℕ) (x : Micro.Site) : Grid k := (clip k x.1,clip k x.2)

def toLattice (p : Grid k) : Micro.Site := (p.1.val,p.2.val)

theorem toLattice_mem (p : Grid k) : toLattice p ∈ origins 0 k := by
  rw [mem_origins]
  dsimp [toLattice]
  omega

@[simp] theorem toGrid_toLattice (p : Grid k) : toGrid k (toLattice p) = p := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp [toGrid,toLattice,clip] <;> omega

theorem toLattice_toGrid (hx : x ∈ origins 0 k) : toLattice (toGrid k x) = x := by
  rw [mem_origins] at hx
  apply Prod.ext <;> dsimp [toGrid,toLattice,clip] <;> omega

def gridEquiv (k : ℕ) : ↥(origins 0 k) ≃ Grid k where
  toFun x := toGrid k x.val
  invFun p := ⟨toLattice p,toLattice_mem p⟩
  left_inv x := Subtype.ext (toLattice_toGrid x.property)
  right_inv p := toGrid_toLattice p

theorem location_eq (p : Grid k) : location p = Micro.atScale (size k) (toLattice p) := by
  apply Complex.ext <;> simp only [location,level,Micro.atScale,Micro.point,toLattice,div_eq_inv_mul,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Int.cast_natCast]

theorem location_grid (hx : x ∈ origins 0 k) : location (toGrid k x) = Micro.atScale (size k) x := by
  rw [location_eq,toLattice_toGrid hx]

theorem origins_card (m k : ℕ) : (origins m k).card = (size k+1-2*m)^2 := by
  simp only [origins,Finset.card_product,Int.card_Icc,← pow_two]
  congr 1
  omega

theorem tendsto_size : Tendsto size atTop atTop :=
  tendsto_atTop_mono (fun k => show k ≤ size k by unfold size; nlinarith) tendsto_id

/-- Omitting the fixed boundary strip costs a vanishing fraction of the tiles. -/
theorem origins_density (m : ℕ) :
    Tendsto (fun k => ((origins m k).card:ℝ)/(size k:ℝ)^2) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => (1-2*(m:ℝ))/(size k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_size)
  have hh : Tendsto (fun k => (1+(1-2*(m:ℝ))/(size k:ℝ))^2) atTop (𝓝 1) := by
    simpa only [add_zero,one_pow] using (ht.const_add 1).pow 2
  refine hh.congr' ?_
  filter_upwards [tendsto_size.eventually (eventually_ge_atTop (2*m))] with k hk
  rw [origins_card,Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
    ← div_pow]
  have hs : (size k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (size_pos k).ne'
  congr 1
  field_simp
  ring

end
end ZilberPink.Spectrum.Scaffold

/-!
## Interior and enlarged lattice squares

Allow two successive translations of size proportional to the
lattice scale. The interior estimate discards a prescribed fraction
of the possible origins. The enlargement stays inside a fixed square.
-/

namespace ZilberPink.Spectrum.Smoothing
open Micro Filter
noncomputable section

def Domain (D O : Finset Site) (N : ℕ) (r : ℝ) : Prop :=
  ∀ x ∈ D, ∀ z : Site, ‖z‖ ≤ r*N → x+z ∈ O

theorem Domain.subset {D O : Finset Site} {N : ℕ} {r : ℝ} (h : Domain D O N r) (hr : 0 ≤ r) : D ⊆ O := by
  intro x hx
  simpa using h x hx 0 (by rw [norm_zero]; positivity)

private def box (N : ℕ) (p : ℤ) : Finset Site :=
  let s := Finset.Icc p ((N:ℤ)-p)
  s ×ˢ s

variable {N : ℕ} {p : ℤ} {x : Site}

private theorem mem_box :
    x ∈ box N p ↔ (p ≤ x.1 ∧ x.1 ≤ (N:ℤ)-p) ∧ (p ≤ x.2 ∧ x.2 ≤ (N:ℤ)-p) := by
  simp only [box,Finset.mem_product,Finset.mem_Icc]

private theorem card_box (h : 2*p ≤ N) : ((box N p).card:ℝ) = ((N:ℝ)+1-2*p)^2 := by
  have he : ((((N:ℤ)-p+1-p).toNat:ℕ):ℤ) = (N:ℤ)+1-2*p := by omega
  have he' : ((((N:ℤ)-p+1-p).toNat:ℕ):ℝ) = (N:ℝ)+1-2*p := by exact_mod_cast he
  simp only [box,Finset.card_product,Int.card_Icc,←pow_two,Nat.cast_pow,he']

private theorem move_box (r : ℝ) (N : ℕ) (p : ℤ) : Domain (box N p) (box N (p-⌊r*N⌋)) N r := by
  intro x hx z hz
  have h (t : ℤ) (ht : ‖t‖ ≤ r*N) : -⌊r*N⌋ ≤ t ∧ t ≤ ⌊r*N⌋ := by
    rw [Int.norm_eq_abs,abs_le] at ht
    have hh : -t ≤ ⌊r*N⌋ := Int.le_floor.mpr (by rw [Int.cast_neg]; linarith only [ht.1])
    exact ⟨by omega,Int.le_floor.mpr ht.2⟩
  obtain ⟨h₁,h₂⟩ := norm_prod_le_iff.mp hz
  obtain ⟨ha,hb⟩ := h z.1 h₁
  obtain ⟨hc,hd⟩ := h z.2 h₂
  rw [mem_box] at hx ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  omega

private theorem box_bound (hN : 1 ≤ N) (hp : -(N:ℤ) ≤ p) (hq : 2*p ≤ N) :
    ((box N p).card:ℝ) ≤ 100*(N:ℝ)^2 := by
  have hp' : -(N:ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (2:ℝ)*p ≤ N := by exact_mod_cast hq
  have hn : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  rw [card_box hq]
  calc
    _ ≤ (10*(N:ℝ))^2 := pow_le_pow_left₀ (by linarith only [hq']) (by linarith only [hp',hn]) _
    _ = _ := by ring

def enlarged : Set ℂ := {z | z.re ∈ Set.Icc (-1) 2 ∧ z.im ∈ Set.Icc (-1) 2}

private theorem enlarged_box (hN : 0 < N) (hp : -(N:ℤ) ≤ p) (hx : x ∈ box N p) :
    atScale N x ∈ enlarged := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hb (z : ℤ) (hz : p ≤ z ∧ z ≤ (N:ℤ)-p) : (N:ℝ)⁻¹ * (z:ℝ) ∈ Set.Icc (-1) 2 := by
    have hl : -(N:ℝ) ≤ z := by exact_mod_cast (hp.trans hz.1)
    have hu : (z:ℝ) ≤ 2*N := by exact_mod_cast (show z ≤ 2*(N:ℤ) by omega)
    rw [inv_mul_eq_div]
    exact ⟨(le_div_iff₀ hn).mpr (by rwa [neg_one_mul]),(div_le_iff₀ hn).mpr hu⟩
  change _ ∧ _
  simp only [atScale,Micro.point,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  exact ⟨hb _ (mem_box.mp hx).1,hb _ (mem_box.mp hx).2⟩

private theorem box_zero (N : ℕ) : box N 0 = grid N := by simp [box,grid]

theorem upper_domain (N : ℕ) (hN : 2 ≤ N) :
    ∃ D O : Finset Site, Domain (grid N) D N (1/4) ∧ Domain D O N (1/4) ∧
      (D.card:ℝ) ≤ 100*(N:ℝ)^2 ∧ ∀ x ∈ O, atScale N x ∈ enlarged := by
  let p := ⌊(1/4:ℝ)*N⌋
  have hp : 0 ≤ p := Int.floor_nonneg.mpr (by positivity)
  have hp' : 2*p ≤ N := by
    have h : (p:ℝ) ≤ (1/4:ℝ)*N := Int.floor_le _
    exact_mod_cast (show (2:ℝ)*p ≤ N by linarith only [h,Nat.cast_nonneg (α:=ℝ) N])
  refine ⟨box N (-p),box N (-p-p),?_,move_box (1/4) N (-p),box_bound (by omega) (by omega) (by omega),
    fun _ hx => enlarged_box (by omega) (by omega) hx⟩
  simpa only [zero_sub,box_zero] using move_box (1/4) N 0

/-- A radius chosen before N works for both nested interior squares. -/
theorem lower_domain {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N : ℕ in atTop, ∃ S D : Finset Site,
      (1-η)*(N:ℝ)^2 ≤ S.card ∧ (D.card:ℝ) ≤ 100*(N:ℝ)^2 ∧ Domain S D N r ∧ Domain D (grid N) N r := by
  let r := min (1/8) (η/8)
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  let p := ⌊r*N⌋
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hp : 0 ≤ p := Int.floor_nonneg.mpr (by positivity)
  have hl : (p:ℝ) ≤ r*N := Int.floor_le _
  have hh : (4:ℝ)*p ≤ N := by
    have h : r ≤ 1/8 := min_le_left _ _
    linarith only [hl,hn,mul_le_mul_of_nonneg_right h hn]
  have hu : (4:ℤ)*p ≤ N := by exact_mod_cast hh
  have he : (8:ℝ)*p ≤ η*N := by
    have h : r ≤ η/8 := min_le_right _ _
    linarith only [hl,mul_le_mul_of_nonneg_right h hn]
  refine ⟨box N (p+p),box N p,?_,box_bound hN (by omega) (by omega),?_,?_⟩
  · rw [card_box (by omega),Int.cast_add]
    linarith only [hn,mul_le_mul_of_nonneg_right he hn,sq_nonneg (1-4*(p:ℝ))]
  · simpa only [p,add_sub_cancel_right] using move_box r N (p+p)
  simpa only [p,sub_self,box_zero] using move_box r N p

theorem grid_origins (k : ℕ) : grid (Scaffold.size k) = Scaffold.origins 0 k := by
  simp [grid,Scaffold.origins]

/-- Change variables between lattice points and hidden sites, retaining
both the site and its exact location in the reference square. -/
theorem sum_reference (k : ℕ) (u : Scaffold.Grid k → ℂ → ℝ) :
    ∑ x ∈ grid (Scaffold.size k), u (Scaffold.toGrid k x) (atScale (Scaffold.size k) x) =
      ∑ p, u p (Scaffold.location p) := by
  rw [grid_origins,← (Scaffold.gridEquiv k).sum_comp,← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro x _
  exact congrArg (u (Scaffold.toGrid k x.val)) (Scaffold.location_grid x.property).symm

theorem coarse_location {d k : ℕ} (hd : 0 < d) (hx : x ∈ grid (d*Scaffold.size k)) :
    dist (atScale (d*Scaffold.size k) x) (Scaffold.location (Scaffold.toGrid k (coarse d x))) ≤
      2 / (Scaffold.size k:ℝ) := by
  rw [Scaffold.location_grid (grid_origins k ▸ coarse_mem hd hx)]
  exact coarse_dist hd _ _

/-- Translations by the two opposite corners of the margin commute
with division by the refinement factor. -/
theorem Domain.coarse_origin {D : Finset Site} {d k m : ℕ} {r : ℝ}
    (h : Domain D (grid (d*Scaffold.size k)) (d*Scaffold.size k) r)
    (hd : 0 < d) (hm : (m:ℝ) ≤ r*Scaffold.size k) (hx : x ∈ D) :
    coarse d x ∈ Scaffold.origins m k := by
  have hs (y : Site) (hy : ‖y‖ ≤ (m:ℝ)) : coarse d x + y ∈ grid (Scaffold.size k) := by
    rw [← coarse_shift hd]
    apply coarse_mem hd
    apply h x hx
    have he : enlarge d y = d • y := by apply Prod.ext <;> simp [enlarge]
    rw [he,Nat.cast_mul]
    exact norm_nsmul_le.trans ((mul_le_mul_of_nonneg_left (hy.trans hm) (Nat.cast_nonneg d)).trans_eq
      (mul_left_comm _ _ _))
  let a : Site := (m,m)
  have ha : ‖a‖ ≤ (m:ℝ) := norm_prod_le_iff.mpr ⟨by simp [a],by simp [a]⟩
  have h₁ := mem_grid.mp (hs a ha)
  have h₂ := mem_grid.mp (hs (-a) (by rwa [norm_neg]))
  simp only [a,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg] at h₁ h₂
  rw [Scaffold.mem_origins]
  omega

end
end ZilberPink.Spectrum.Smoothing

/-!
## The scaffold and its translated tiles

The margin and retained sites remain fixed as the lattice grows.
To obtain a square certificate it remains to prove the lower and
upper spectral estimates on this family.
-/

namespace ZilberPink.Spectrum.Scaffold
open Tensor NumberField Filter Square Scaled
open scoped Topology
noncomputable section

variable {ι κ : Type} [DecidableEq ι] {K : Type*} [Field K]
    {k : ℕ} (a : Anchor ι k) (q m : ℕ) (w : κ → Micro.Site) (T : Raw κ K)

def family : TileFamily ι (Sites ι k) κ ↥(origins m k) K where
  scaffold := raw a K q
  tile := T
  retained := Function.Embedding.inl
  hidden x i := .inr (toGrid k (x.val + w i))
  separate _ _ _ := Sum.inl_ne_inr

theorem tile_location (hw : ∀ i, ‖w i‖ ≤ (m:ℝ)) (x : origins m k) (i : κ) :
    location (toGrid k (x.val + w i)) = Micro.atScale (size k) (x.val + w i) :=
  location_grid (shift_mem x.property (hw i))

instance [Nonempty ι] : Nontrivial (Sites ι k) :=
  ⟨⟨.inl (Classical.arbitrary ι),.inr (0,0),Sum.inl_ne_inr⟩⟩

variable [Fintype ι] [Fintype κ] [DecidableEq κ] [Nontrivial κ]
    (hq : 0 < q) (hT : ofRaw T ≠ 0)
include hq hT

private theorem total_eval (f : Tensor (Sites ι k) K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    0 < f (family a q m w T).total ∧
    Real.log (f (family a q m w T).total) =
      (∑ l, lineWidth a (width f) l)*Real.log q +
        ∑ x, Real.log (f (place ((family a q m w T).hidden x) (ofRaw T))) := by
  have h : 0 < f (ofRaw (raw a K q)) := by
    refine zero_lt_one.trans_le ?_
    simpa using hf _ _ (Tensor.bounded.one (nonzero a K q hq))
  let g x := place ((family a q m w T).hidden x) (ofRaw T)
  have hx x : 0 < f (g x) := value_pos f hf _ hT
  have hp : 0 < ∏ x, f (g x) := Finset.prod_pos fun x _ => hx x
  have he : f (family a q m w T).total = f (ofRaw (raw a K q)) * ∏ x, f (g x) := by
    rw [TileFamily.total,map_mul,map_prod]
    rfl
  rw [he]
  refine ⟨mul_pos h hp,?_⟩
  rw [Real.log_mul h.ne' hp.ne',Real.log_prod (fun x _ => (hx x).ne'),price a K q hq f hf]
  rfl

theorem total_price (f : Tensor (Sites ι k) K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f) :
    Real.log (f (family a q m w T).total) =
      (∑ l, lineWidth a (width f) l)*Real.log q +
        ∑ x, Real.log (f (place ((family a q m w T).hidden x) (ofRaw T))) :=
  (total_eval a q m w T hq hT f hf).2

variable [Nontrivial ι]

theorem total_nonzero : (family a q m w T).total ≠ 0 := by
  obtain ⟨f,hf⟩ := Tensor.exists_monotone (ι:=Sites ι k) (K:=K)
  intro h
  have ht := (total_eval a q m w T hq hT f hf).1
  rw [h,map_zero] at ht
  exact ht.false

omit hq hT

/-- The card estimate uses strict slack at density one, regardless of
the sign of the tile price minus the allowance. -/
theorem count_estimates (m : ℕ) (p d : ℝ) (hd : 1 ≤ d) :
    ∀ᶠ k : ℕ in atTop, (size k:ℝ)^2/2 ≤ (origins m k).card ∧
      (origins m k).card * (p-98*d) ≤ (size k:ℝ)^2*(p-11) := by
  have h := origins_density m
  have hh := (h.mul_const (p-98*d)).eventually (eventually_lt_nhds (show 1*(p-98*d) < p-11 by linarith))
  filter_upwards [hh,h.eventually (eventually_gt_nhds (show (1:ℝ)/2 < 1 by norm_num))] with k hk h'
  have hs : 0 < (size k:ℝ)^2 := pow_pos (Nat.cast_pos.mpr (size_pos k)) _
  rw [div_mul_eq_mul_div,div_lt_iff₀ hs] at hk
  rw [lt_div_iff₀ hs] at h'
  constructor <;> linarith only [hk,h']

variable [NumberField K] [Scaling K]

/-- For this construction the only estimates still required are the
lower and upper bounds on spectral extensions. -/
theorem amplifies (a : ∀ k, Anchor ι k) (q m : ℕ) (w : κ → Micro.Site) (T : Raw κ K)
    (hq : 0 < q) (hT : ofRaw T ≠ 0) (f : Tensor κ K →+* ℝ) (V d W h : ℝ)
    (hd : 1 ≤ d) (hW : 0 < W) (hh : 2 < 2*h+tilePrice f V T)
    (A : Finset (FinitePlace K)) (e z : InfinitePlace K ⊕ ↥A → T.Index → K)
    (p : Points ι K) (U : Set (Points ι K)) (hp : ∀ x y, blocked x y → p.val x ≤ p.val y)
    (ho : IsOpen U) (hu : p ∈ U)
    (hlo : ∀ᶠ k : ℕ in atTop, ∀ F : Tensor (Sites ι k) K →+* ℝ, MonotoneMap blocked F → ∀ g ∈ U,
      let S := family (a k) q m w T
      let b := width F (Finset.univ.image S.retained)
      0 < b → (∀ x, Real.log (F (place S.retained x)) = b * Real.log (g.val x)) →
        b * size k * (2*h+tilePrice f V T-1) ≤ W * Real.log (F S.total))
    (hup : ∀ᶠ k : ℕ in atTop, ∀ v g, g ∈ U →
      Nonempty ((family (a k) q m w T).Upper (e v) (z v) (size k) g W h d
        (tilePrice f V {T with val := e v}) (tilePrice f V {T with val := z v}))) :
    Amplifies f V d A T e z := by
  let M := max (2*h+tilePrice f V T+1) (W*(8*Real.log q))
  refine ⟨ι,inferInstance,inferInstance,inferInstance,W,h,M,p,U,hW,hh,
    (lt_add_one _).trans_le (le_max_left _ _),hp,ho,hu,fun ε hε => ?_⟩
  have hb : ∀ᶠ k : ℕ in atTop, Bounds (family (a k) q m w T) f V d W h M U A e z ε (size k) := by
    filter_upwards [hlo,hup,norm_small (ι:=ι) K q hq hε,count_estimates m (tilePrice f V T) d hd]
      with k hlo hup hn hc
    refine ⟨total_nonzero (a k) q m w T hq hT,integral (a k) K q,fun v => (hn (a k) (Lift.toPlace v)).2,
      ?_,?_,?_,hlo,hup⟩
    · have ht := mul_le_mul_of_nonneg_left (retained_bound (a k) K q) hW.le
      rw [mul_left_comm] at ht
      exact ht.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _))
    · simpa only [Fintype.card_coe] using hc.1
    rw [Fintype.card_coe]
    exact hc.2
  apply frequently_atTop.mpr
  intro N
  obtain ⟨k,hk,hk'⟩ := (hb.and (tendsto_size.eventually (eventually_ge_atTop N))).exists
  let S := family (a k) q m w T
  exact ⟨size k,hk',Sites ι k,↥(origins m k),inferInstance,inferInstance,inferInstance,inferInstance,
    S.scaffold,S.retained,S.hidden,S.separate,hk⟩

end
end ZilberPink.Spectrum.Scaffold
