import ZilberPink.Spectrum.Square.Model
import ZilberPink.Spectrum.Square.Increments

/-!
# Prices on short increments

A long step of k grid units and the corresponding short
step have the same starting point. Comparing the latter to
the fraction 1/k on the long segment uses one parameter k
for all legs of the tensor.
-/

namespace ZilberPink.Spectrum.Micro
open Tensor Curvature Square ModularFamily
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
  (G : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
  (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)

theorem point_add (x y : Site) : point (x+y) = point x + point y := by
  apply Complex.ext <;> simp [point]

theorem shift_point (N k : ℕ) (x y : Site) :
    atScale N (x + k • y) = ((k:ℝ)/N) • point y + atScale N x := by
  have h : k • y = enlarge k y := by ext <;> simp [enlarge]
  rw [h,atScale,point_add,point_enlarge,smul_add,smul_smul,inv_mul_eq_div,add_comm]
  rfl

include hw hd hdil in
theorem shift_price (C : Config Site) (T : Tensor C.leg K) (N k : ℕ) (x : Site) :
    G.prices (Config.of (fun i => atScale N (x + k • C.point i))) T =
      (k:ℝ)/N * G.prices (C.move point) T := by
  refine (congrArg (fun p : C.leg → ℂ => G.prices (Config.of p) T)
    (funext fun i => shift_point N k x (C.point i))).trans ?_
  exact (G.translate hw hd ((C.move point).move (((k:ℝ)/N) • ·)) T (atScale N x)).trans
    (hdil ((k:ℝ)/N) (by positivity) (C.move point) T)

abbrev Test (K : Type*) [Field K] := PriceTest Site K

def directions (T : Finset (Test K)) (E : Finset (Site × Site)) : Finset (Site × Site) :=
  T.biUnion (fun t => Finset.univ.image (fun i => (0,t.1.point i))) ∪
    E.image (fun pair => (pair.1,pair.2-pair.1))

omit [NumberField K] in
theorem mem_direction {T : Finset (Test K)} {t : Test K} (ht : t ∈ T) (E) (i : t.1.leg) :
    (0,t.1.point i) ∈ directions T E :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

omit [NumberField K] in
theorem mem_pair {E : Finset (Site × Site)} {p : Site × Site} (hp : p ∈ E) (T : Finset (Test K)) :
    (p.1,p.2-p.1) ∈ directions T E :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)

/-- One constant bounds the movement of all the listed tensors,
regardless of the order or the target metric space. -/
theorem lipschitz_list (T : Finset (Test K)) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ T, ∀ (m : OrderKind) (P : Model K m) (p q : t.1.leg → P.X) (d : ℝ),
      0 ≤ d → (∀ i, dist (p i) (q i) ≤ d) → |P.value t.2 p - P.value t.2 q| ≤ b*d := by
  choose b _ hb using fun t : T => Model.exists_lip K t.val.1.leg t.val.2
  obtain ⟨B,hB⟩ := Finite.exists_le b
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun t ht m P p q d hd' he => ?_⟩
  exact (hb ⟨t,ht⟩ m P p q d hd' he).trans
    (mul_le_mul_of_nonneg_right ((hB _).trans (le_max_right _ _)) hd')

variable {m : OrderKind} (P : Model K m) {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

theorem small_price (T : Tensor ι K) {N k : ℕ} (hn : 0 < N) (hk : 0 < k)
    {ρ A H B : ℝ} (hρ : 0 < ρ) (hstep : ρ*N ≤ k) (hB : 0 ≤ B)
    (x : P.X) (s p q : ι → P.X)
    (hp : ∀ i, Splits (k:ℝ)⁻¹ x (q i) (p i))
    (hnear : |P.value T s - P.value T p| ≤ A / N)
    (hfar : P.value T q ≤ (k:ℝ)/N*H + B) :
    N * P.value T s ≤ H + A + B / ρ := by
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr hn
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hv := P.radial T p q x (inv_nonneg.mpr hk'.le)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hk)) hp
  have hl : (N:ℝ) * (k:ℝ)⁻¹ ≤ ρ⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hk',inv_mul_eq_div,le_div_iff₀ hρ,mul_comm]
    exact hstep
  calc
    _ ≤ N * ((k:ℝ)⁻¹ * ((k:ℝ)/N*H+B) + A/N) := by
      apply mul_le_mul_of_nonneg_left _ hn'.le
      linarith only [(le_abs_self _).trans hnear,hv,mul_le_mul_of_nonneg_left hfar (inv_nonneg.mpr hk'.le)]
    _ = H + A + (N:ℝ)*(k:ℝ)⁻¹*B := by field_simp; ring
    _ ≤ _ := by rw [div_eq_inv_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_right hl hB) _

end
end ZilberPink.Spectrum.Micro

/-!
## Distortion at the retained anchors
-/

namespace ZilberPink.Spectrum.Square
open Tensor ModularFamily Micro
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
    (G : ModularFamily K W) {mode : OrderKind} (P : Model K mode)

def asPlane (t : Test K) : PriceTest ℂ K := ⟨t.1.move point,t.2⟩

structure Close (T : Finset (Test K)) (a : ℂ → P.X) (δ : ℝ) : Prop where
  pair : ∀ x ∈ box, ∀ y ∈ box, |dist (a x) (a y) - dist x y| ≤ δ
  price : ∀ t ∈ T, ∀ p : t.1.leg → ℂ, (∀ i, p i ∈ box) →
    |P.value t.2 (a ∘ p) - G.prices (Config.of p) t.2| ≤ δ

variable {G P}

theorem Close.mono {T T' : Finset (Test K)} {a : ℂ → P.X} {δ ε : ℝ}
    (h : Close G P T a δ) (ht : T' ⊆ T) (he : δ ≤ ε) : Close G P T' a ε :=
  ⟨fun _ hx _ hy => (h.pair _ hx _ hy).trans he,fun t hv y hy => (h.price t (ht hv) y hy).trans he⟩

theorem MeshOn.close {δ : ℝ} {T : Finset (Test K)} {U : Finset (PriceTest ℂ K)}
    (A : Mesh G U δ) (hU : ∀ t ∈ T, asPlane t ∈ U) {q : MeshPoint A.C K} (hq : q ∈ A.U)
    (f : A.C.leg → P.X) (hf : ∀ x, P.value x f = W A.C * Real.log (q.val x)) :
    Close G P T (f ∘ A.anchor) δ := by
  constructor
  · intro x hx y hy
    rw [Function.comp_apply,Function.comp_apply,P.dist_eq,hf,mul_div_assoc]
    exact A.pair q hq x hx y hy
  intro t ht y hy
  rw [Function.comp_assoc,P.placed,hf]
  exact A.price q hq (asPlane t) (hU t ht) y hy

end
end ZilberPink.Spectrum.Square

/-!
## Upper prices and pair distances at the lattice scale

This is the finite-list discrete version of the upper microscopic
estimate in §A4 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*. Bounds on the long steps come from the macroscopic
price comparisons. The interpolation fraction is common to all
legs, so joint convexity applies. The result works in both models.
-/

namespace ZilberPink.Spectrum.Micro
open Filter Curvature Square
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
  (G : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
  (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)

private theorem pair_norm (x y : Site) : ‖point (y-x)‖ = dist (point x) (point y) := by
  have h := point_add (y-x) x
  rw [sub_add_cancel] at h
  rw [dist_comm, dist_eq_norm, h, add_sub_cancel_right]

private theorem distortion {m : OrderKind} {P : Model K m} {a : ℂ → P.X}
    {T : Finset (Test K)} {D : Finset Site} {g : Site → P.X} {ξ : ℝ} {N : ℕ}
    (hbox : ∀ x ∈ D, atScale N x ∈ box) (hc : Close G P T a ξ)
    (hg : ∀ x ∈ D, dist (g x) (a (atScale N x)) ≤ ξ) :
    ∀ x ∈ D, ∀ y ∈ D, |dist (g x) (g y) - dist (atScale N x) (atScale N y)| ≤ 3*ξ := by
  intro x hx y hy
  have h₁ := dist_triangle4 (g x) (a (atScale N x)) (a (atScale N y)) (g y)
  have h₂ := dist_triangle4 (a (atScale N x)) (g x) (g y) (a (atScale N y))
  rw [dist_comm (a (atScale N y)) (g y)] at h₁
  rw [dist_comm (a (atScale N x)) (g x)] at h₂
  obtain ⟨hl,hu⟩ := abs_le.mp (hc.pair _ (hbox x hx) _ (hbox y hy))
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hl,hu,hg x hx,hg y hy]

include hw hd hdil in
private theorem test_le {T : Finset (Test K)} {t : Test K} (ht : t ∈ T)
    {b ρ θ ξ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hθ : 0 ≤ θ) (hξ : 0 ≤ ξ)
    {N k : ℕ} (hn : 0 < N) (hk : 0 < k) (hstep : ρ*N ≤ k)
    {m : OrderKind} {P : Model K m} {a : ℂ → P.X} (hclose : Close G P T a ξ)
    (hlip : ∀ (p q : t.1.leg → P.X) (d : ℝ), 0 ≤ d → (∀ i, dist (p i) (q i) ≤ d) →
      |P.value t.2 p - P.value t.2 q| ≤ b*d)
    {g : Site → P.X} {x : Site} {p : t.1.leg → P.X}
    (hbox : ∀ i, atScale N (x + k • t.1.point i) ∈ box)
    (hg : ∀ i, dist (g (x + k • t.1.point i)) (a (atScale N (x + k • t.1.point i))) ≤ ξ)
    (hs : ∀ i, Splits (k:ℝ)⁻¹ (g x) (g (x + k • t.1.point i)) (p i))
    (hp : ∀ i, N * dist (g (x + t.1.point i)) (p i) ≤ θ) :
    N * P.value t.2 (fun i => g (x+t.1.point i)) ≤
      G.prices (t.1.move point) t.2 + b*θ + (b+1)*ξ/ρ := by
  let s (i : t.1.leg) := g (x+t.1.point i)
  let q (i : t.1.leg) := g (x + k • t.1.point i)
  let z (i : t.1.leg) := atScale N (x + k • t.1.point i)
  have hnear : |P.value t.2 s - P.value t.2 p| ≤ b*θ/N := by
    rw [mul_div_assoc]
    refine hlip s p _ (by positivity) fun i => (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr ?_
    rw [mul_comm]
    exact hp i
  have hfar : P.value t.2 q ≤ (k:ℝ)/N * G.prices (t.1.move point) t.2 + (b+1)*ξ := by
    have h₁ := (abs_le.mp (hlip q (a ∘ z) ξ hξ hg)).2
    have h₂ := (abs_le.mp (hclose.price t ht z hbox)).2
    have hz : G.prices (Config.of z) t.2 = (k:ℝ)/N * G.prices (t.1.move point) t.2 :=
      shift_price G hw hd hdil t.1 t.2 N k x
    linarith only [h₁,h₂,hz]
  exact small_price P t.2 hn hk hρ hstep (by positivity) (g x) s p q hs hnear hfar

/-- Choose the error on replacements first. Once their macroscopic
length fraction is known, choose the anchor tolerance. -/
private theorem tolerance {η b : ℝ} (hη : 0 < η) (hb : 0 < b) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ η ∧ ∀ ρ ζ : ℝ, 0 < ρ → 0 < ζ → ∃ ξ : ℝ,
      0 < ξ ∧ 3*ξ ≤ ζ ∧ b*θ + (b+1)*ξ/ρ ≤ η := by
  let θ := min η (η/(2*b))
  have hθ : 0 < θ := lt_min hη (by positivity)
  refine ⟨θ,hθ,min_le_left _ _, fun ρ ζ hρ hζ => ?_⟩
  let ξ := min (ζ/3) (η*ρ/(2*(b+1)))
  have h₁ : θ * (2*b) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₂ : ξ * (2*(b+1)) ≤ η*ρ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₃ : (b+1)*ξ/ρ ≤ η/2 := (div_le_iff₀ hρ).mpr (by linarith only [h₂])
  have h₄ : ξ ≤ ζ/3 := min_le_left _ _
  exact ⟨ξ,lt_min (by positivity) (by positivity),by linarith only [h₄],by linarith only [h₁,h₃]⟩

include hw hd hdil in
/-- Upper prices and two-sided distances hold simultaneously at
all but `η*N^2` origins. The direction list is allowed to contain
additional tests, for instance horizontal and vertical steps. -/
theorem local_values (T : Finset (Test K)) (E I : Finset (Site × Site))
    (hI : directions T E ⊆ I) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ N : ℕ in atTop, ∀ (S D : Finset Site),
      (D.card:ℝ) ≤ 100*(N:ℝ)^2 →
      (∀ x ∈ S, ∀ z : Site, ‖z‖ ≤ r*N → x+z ∈ D) →
      (∀ x ∈ D, atScale N x ∈ box) →
      ∀ (m : OrderKind) (P : Model K m) (a : ℂ → P.X), Close G P T a ξ →
      ∀ g : Site → P.X, (∀ x ∈ D, dist (g x) (a (atScale N x)) ≤ ξ) →
        (∀ x ∈ D, ∀ i : I, N * dist (g x) (g (x+i.val.2)) ≤ ‖point i.val.2‖ + ξ) →
        (∀ x ∈ S, ∀ i : I, x+i.val.1 ∈ D ∧ x+i.val.1+i.val.2 ∈ D) ∧
        ∃ A : Finset Site, A ⊆ S ∧ (S.card:ℝ) - A.card ≤ η*(N:ℝ)^2 ∧ ∀ x ∈ A,
          (∀ t ∈ T, N * P.value t.2 (fun i => g (x+t.1.point i)) ≤ G.prices (t.1.move point) t.2 + η) ∧
          (∀ q ∈ E, |N * dist (g (x+q.1)) (g (x+q.2)) - dist (point q.1) (point q.2)| ≤ η) := by
  let u (i : I) := i.val.1
  let v (i : I) := i.val.2
  obtain ⟨b,hb,hlip⟩ := lipschitz_list T
  obtain ⟨θ,hθ,hθη,htol⟩ := tolerance hη hb
  obtain ⟨ρ,hρ,hgeom⟩ := geometry.{0,0} u v hr
  obtain ⟨ζ,hζ,hgeom⟩ := hgeom θ hθ
  obtain ⟨ξ,hξ,hξ',hcost⟩ := htol ρ ζ hρ hζ
  have hξζ : ξ ≤ ζ := by linarith only [hξ,hξ']
  refine ⟨ξ,hξ,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hgeom] with N hn hgeom
  intro S D hsize hdom hbox m P a hc g hg hstep
  obtain ⟨hshort,A,hAS,hcard,hgood⟩ := hgeom S D hsize hdom P.cat0 g
    (fun x hx y hy => (distortion G hbox hc hg x hx y hy).trans hξ')
    (fun x hx i => (hstep x hx i).trans (add_le_add_right hξζ _))
  refine ⟨hshort,A,hAS,hcard.trans (mul_le_mul_of_nonneg_right hθη (sq_nonneg _)),fun x hx => ?_⟩
  obtain ⟨k,hk,hk',p,hp⟩ := hgood x hx
  constructor
  · intro t ht
    let j (i : t.1.leg) : I := ⟨(0,t.1.point i),hI (mem_direction ht E i)⟩
    have hh (i : t.1.leg) :
        x+k • t.1.point i ∈ D ∧ Splits (k:ℝ)⁻¹ (g x) (g (x + k • t.1.point i)) (p (j i)) ∧
          N * dist (g (x+t.1.point i)) (p (j i)) ≤ θ := by
      obtain ⟨ha,_,hs,he⟩ := hp (j i)
      simp only [u,v,j,add_zero] at ha hs he
      exact ⟨ha,hs,he⟩
    have ht' := test_le G hw hd hdil ht hb hρ hθ.le hξ.le hn hk hk' hc (hlip t ht m P)
      (fun i => hbox _ (hh i).1) (fun i => hg _ (hh i).1) (fun i => (hh i).2.1) (fun i => (hh i).2.2)
    linarith only [ht',hcost]
  intro q hq
  let i : I := ⟨(q.1,q.2-q.1), hI (mem_pair hq T)⟩
  have hh := (hp i).2.1.trans hθη
  change |N * dist (g (x+q.1)) (g (x+q.1+(q.2-q.1))) - ‖point (q.2-q.1)‖| ≤ η at hh
  rwa [show x+q.1+(q.2-q.1) = x+q.2 by abel, pair_norm] at hh

end
end ZilberPink.Spectrum.Micro

/-!
## Microscopic estimates after directional smoothing

For §A4 of OpenAI's *Adelic comparison for tensors and Hodge
filtrations*, an error bound summed over the outer domain
suffices. The same smoothing length works for all qualifying
maps and both spectral orders.
-/

namespace ZilberPink.Spectrum.Micro
open Filter Curvature Square
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
  (G : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
  (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)

include hw hd hdil in
/-- Averages have uniform step bounds on the middle domain and
simultaneous upper prices and pair distance estimates at all
but `η*N^2` origins in the inner domain. -/
theorem smooth_values (T : Finset (Test K)) (E I : Finset (Site × Site))
    (hI : directions T E ⊆ I) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    let v := fun i : I => i.val.2
    ∃ δ ξ : ℝ, 0 < δ ∧ δ ≤ r ∧ δ ≤ η ∧ 0 < ξ ∧
      ∀ᶠ N : ℕ in atTop, ∃ k : ℕ, ∃ hk : NeZero k, Smoothing.Scale v δ ξ N k ∧
        ∀ (S D O : Finset Site),
        (D.card:ℝ) ≤ 100*(N:ℝ)^2 →
        (∀ x ∈ S, ∀ z : Site, ‖z‖ ≤ r*N → x+z ∈ D) →
        (∀ x ∈ D, ∀ z : Site, ‖z‖ ≤ r*N → x+z ∈ O) →
        (∀ x ∈ O, atScale N x ∈ box) →
        ∀ (m : OrderKind) (P : Model K m) (a : ℂ → P.X), Close G P T a ξ →
        ∀ f : Site → P.X, (∑ x ∈ O, dist (f x) (a (atScale N x))) ≤ ξ*(N:ℝ)^2 →
          letI := hk
          let g := Smoothing.smooth P.busemann P.along v k f
          (∀ x ∈ D, dist (g x) (a (atScale N x)) ≤ η) ∧
          (∀ x ∈ D, ∀ i : I, N * dist (g x) (g (x+v i)) ≤ ‖point (v i)‖ + η) ∧
          (∀ x ∈ S, ∀ i : I, x+i.val.1 ∈ D ∧ x+i.val.1+v i ∈ D) ∧
          ∃ A : Finset Site, A ⊆ S ∧ (S.card:ℝ) - A.card ≤ η*(N:ℝ)^2 ∧ ∀ x ∈ A,
            (∀ t ∈ T, N * P.value t.2 (fun i => g (x+t.1.point i)) ≤ G.prices (t.1.move point) t.2 + η) ∧
            (∀ q ∈ E, |N * dist (g (x+q.1)) (g (x+q.2)) - dist (point q.1) (point q.2)| ≤ η) := by
  intro v
  obtain ⟨ζ,hζ,hlocal⟩ := local_values G hw hd hdil T E I hI hr hη
  let δ := min r (min η ζ)
  have hδ : 0 < δ := lt_min hr (lt_min hη hζ)
  have hδr : δ ≤ r := min_le_left _ _
  have hδη : δ ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hδζ : δ ≤ ζ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ξ,hξ,hscale⟩ := Smoothing.eventually_scale v hδ
  refine ⟨δ,ξ,hδ,hδr,hδη,hξ,?_⟩
  filter_upwards [hlocal,hscale] with N hlocal hscale
  obtain ⟨k,hk⟩ := hscale
  haveI : NeZero k := ⟨hk.kpos.ne'⟩
  refine ⟨k,inferInstance,hk,?_⟩
  intro S D O hsize hdom hout hbox m P a hc f herr
  let g := Smoothing.smooth P.busemann P.along v k f
  have hξζ : ξ ≤ ζ := by
    have h : 0 ≤ ξ*(N:ℝ)^2/(k:ℝ)^2 := by positivity
    linarith only [hk.error,h,hδζ,hδ]
  have hDO : D ⊆ O := by
    intro x hx
    simpa using hout x hx 0 (by rw [norm_zero]; positivity)
  have ha (x : Site) (hx : x ∈ O) (y : Site) (hy : y ∈ O) :
      dist (a (atScale N x)) (a (atScale N y)) ≤ dist (atScale N x) (atScale N y) + ξ := by
    linarith only [(abs_le.mp (hc.pair _ (hbox x hx) _ (hbox y hy))).2]
  have hs (x : Site) (hx : x ∈ D) :=
    hk.estimates P.busemann P.along O f (a ∘ atScale N) ha herr x
      (fun z hz => hout x hx z (hz.trans (mul_le_mul_of_nonneg_right hδr (Nat.cast_nonneg N))))
  have hn (t : ℝ) (ht : δ ≤ t) (x : Site) (hx : x ∈ D) :
      dist (g x) (a (atScale N x)) ≤ t := (hs x hx).1.trans ht
  have hv (t : ℝ) (ht : δ ≤ t) (x : Site) (hx : x ∈ D) (i : I) :
      N * dist (g x) (g (x+v i)) ≤ ‖point (v i)‖ + t :=
    ((hs x hx).2 i).trans (add_le_add_right ht _)
  exact ⟨hn η hδη,hv η hδη,hlocal S D hsize hdom (fun x hx => hbox x (hDO hx))
    m P a (hc.mono (Finset.Subset.refl _) hξζ) g (hn ζ hδζ) (hv ζ hδζ)⟩

end
end ZilberPink.Spectrum.Micro
