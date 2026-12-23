import ZilberPink.FrickeCartanTests
import ZilberPink.BKUImages
import ZilberPink.SmallMovingEveryLevel
import ZilberPink.Monodromy.Width
import ZilberPink.BKUCrossMonodromy
import ZilberPink.RationalCurves.Neat

/-!
# Zilber–Pink on a punctured line with three quadratic peripheral returns
-/

/-!
## Quadratic equations for invertible returns
-/

namespace ZilberPink.Coordinates

open Matrix
noncomputable section
variable {r : ℕ} {A B : Mat r}

/-- The constant term can be chosen nonzero for an invertible matrix
of minimal polynomial degree at most two. -/
def QuadraticReturn (A : Mat r) : Prop :=
  ∃ a b : ℂ, b ≠ 0 ∧ A*A = a • A + b • (1 : Mat r)

theorem QuadraticReturn.linear (h : QuadraticReturn A) (h₁ : A * B = 1) :
    ∃ a b : ℂ, b ≠ 0 ∧ A = a • (1 : Mat r) + b • B := by
  obtain ⟨a, b, hb, he⟩ := h
  have ht := congrArg (· * B) he
  dsimp only at ht
  rw [mul_assoc, h₁, mul_one, add_mul, smul_mul_assoc, smul_mul_assoc, h₁, one_mul] at ht
  exact ⟨a, b, hb, ht⟩

theorem QuadraticReturn.inverse (h : QuadraticReturn A) (h₁ : A*B = 1) (h₂ : B*A = 1) :
    QuadraticReturn B := by
  obtain ⟨a, b, hb, he⟩ := h.linear h₁
  rw [he, mul_add, mul_smul_comm, mul_smul_comm, mul_one] at h₂
  have ht : b • (B * B) = (1 : Mat r) - a • B := eq_sub_of_add_eq' h₂
  refine ⟨-(b⁻¹*a), b⁻¹, inv_ne_zero hb, ?_⟩
  rw [← inv_smul_smul₀ hb (B * B), ht, smul_sub, smul_smul, neg_smul, sub_eq_add_neg, add_comm]

end
end ZilberPink.Coordinates

/-!
## Two generators and a quadratic equation for their product
-/

namespace ZilberPink.Coordinates
open Matrix Set
noncomputable section
variable {r : ℕ}

namespace QuadraticReturn

private theorem inverse_mem (K : Submodule ℂ (Mat r)) {A B : Mat r}
    (h : QuadraticReturn A) (h₁ : A * B = 1) (hx : 1 ∈ K) (hy : A ∈ K) : B ∈ K := by
  obtain ⟨a, b, hb, he⟩ := h.linear h₁
  rw [he] at hy
  exact (K.smul_mem_iff hb).mp ((K.add_mem_iff_right (K.smul_mem a hx)).mp hy)

/-- Reversing the order of the generators introduces no new
direction because the inverse of their product is linear in it. -/
private theorem reverse_mem {A B : RationalChange r} (K : Submodule ℂ (Mat r))
    (ha : QuadraticReturn A.l) (hb : QuadraticReturn B.l) (hc : QuadraticReturn (A.l * B.l))
    (h₀ : 1 ∈ K) (h₁ : A.l ∈ K) (h₂ : B.l ∈ K) (h₃ : A.l * B.l ∈ K) : B.l * A.l ∈ K := by
  have hAB : (A.l * B.l) * (B.v * A.v) = 1 := by rw [← mul_assoc, mul_assoc A.l, B.lv, mul_one, A.lv]
  have hh := inverse_mem K hc hAB h₀ h₃
  have hB := inverse_mem K hb B.lv h₀ h₂
  obtain ⟨a, b, _, he⟩ := ha.linear A.lv
  have hBA : B.v * A.l ∈ K := by
    rw [he, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    exact K.add_mem (K.smul_mem _ hB) (K.smul_mem _ hh)
  obtain ⟨c, d, _, he'⟩ := hb.linear B.lv
  rw [he', add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
  exact K.add_mem (K.smul_mem _ h₁) (K.smul_mem _ hBA)

private theorem inv_preserves (K : Submodule ℂ (Mat r)) (A : RationalChange r)
    (h : ∀ X ∈ K, A.l * X ∈ K) {Y : Mat r} (hy : Y ∈ K) : A.v * Y ∈ K := by
  let f := ((LinearMap.mulLeft ℂ A.l).comp K.subtype).codRestrict K fun x => h _ x.property
  have hh (x : K) : A.v * (f x).val = x.val := by
    change A.v * (A.l * x.val) = _
    rw [← mul_assoc, A.vl, one_mul]
  have hi : Function.Injective f := fun x y he => Subtype.ext <| by rw [← hh x, ← hh y, he]
  obtain ⟨x, he⟩ := LinearMap.surjective_of_injective hi ⟨Y, hy⟩
  rw [← show (f x).val = Y from congrArg Subtype.val he, hh]
  exact x.property

abbrev generators (A B : RationalChange r) : Set (RationalChange r) :=
  {A, B} ∪ {g | ∃ c : ℂ, g.l = c • (1 : Mat r)}

theorem words {A B : RationalChange r}
    (ha : QuadraticReturn A.l) (hb : QuadraticReturn B.l) (hc : QuadraticReturn (A.l * B.l)) :
    ∃ K : Submodule ℂ (Mat r), Module.finrank ℂ K ≤ 4 ∧
      ∀ R ∈ Subgroup.closure (generators A B), R.l ∈ K := by
  let F : Fin 4 → Mat r := ![1, A.l, B.l, A.l * B.l]
  let K := Submodule.span ℂ (range F)
  have ht (i) : F i ∈ K := Submodule.subset_span (mem_range_self i)
  have h₀ : 1 ∈ K := ht 0
  have h₁ : A.l ∈ K := ht 1
  have h₂ : B.l ∈ K := ht 2
  have h₃ : A.l * B.l ∈ K := ht 3
  have h₄ := reverse_mem K ha hb hc h₀ h₁ h₂ h₃
  have preserve (g : Mat r →ₗ[ℂ] Mat r)
      (h₀ : g 1 ∈ K) (h₁ : g A.l ∈ K) (h₂ : g B.l ∈ K) (h₃ : g (A.l * B.l) ∈ K) :
      K ≤ K.comap g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  obtain ⟨a, b, _, hA⟩ := ha
  obtain ⟨c, d, _, hB⟩ := hb
  have hAA : A.l * A.l ∈ K := hA.symm ▸ K.add_mem (K.smul_mem _ h₁) (K.smul_mem _ h₀)
  have hBB : B.l * B.l ∈ K := hB.symm ▸ K.add_mem (K.smul_mem _ h₂) (K.smul_mem _ h₀)
  have leftA : ∀ X ∈ K, A.l * X ∈ K := by
    apply preserve (LinearMap.mulLeft ℂ A.l) (by simpa using h₁) hAA h₃
    change A.l * (A.l * B.l) ∈ K
    rw [← mul_assoc, hA, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
    exact K.add_mem (K.smul_mem _ h₃) (K.smul_mem _ h₂)
  have rightB : ∀ X ∈ K, X * B.l ∈ K := by
    apply preserve (LinearMap.mulRight ℂ B.l) (by simpa using h₂) h₃ hBB
    change A.l * B.l * B.l ∈ K
    rw [mul_assoc, hB, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
    exact K.add_mem (K.smul_mem _ h₃) (K.smul_mem _ h₁)
  have leftB : ∀ X ∈ K, B.l * X ∈ K := by
    apply preserve (LinearMap.mulLeft ℂ B.l) (by simpa using h₂) h₄ hBB
    change B.l * (A.l * B.l) ∈ K
    rw [← mul_assoc]
    exact rightB _ h₄
  have left (R : RationalChange r) (hR : R ∈ generators A B) : ∀ X ∈ K, R.l * X ∈ K := by
    rcases hR with (rfl | rfl) | ⟨w, hw⟩
    · exact leftA
    · exact leftB
    intro X hx
    rw [hw, smul_mul_assoc, one_mul]
    exact K.smul_mem w hx
  have hdim : Module.finrank ℂ K ≤ 4 := by
    simpa only [Fintype.card_fin] using finrank_range_le_card (R := ℂ) F
  refine ⟨K, hdim, fun R hR => ?_⟩
  refine Subgroup.closure_induction_left (p := fun g _ => g.l ∈ K) h₀ ?_ ?_ hR
  · exact fun x hx _ _ hy => left x hx _ hy
  exact fun x hx _ _ hy => inv_preserves K x (left x hx) hy

end QuadraticReturn

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}

/-- The four-dimensional bound on the span of the loop matrices
leaves monodromy Lie dimension at most three by semisimplicity. -/
theorem Variation.monodromyDimension_of_quadratic (V : Variation M r) (hs : M.Smooth) (z : X)
    {A B : RationalChange r} (h : V.monodromyGroup z ≤ Subgroup.closure (QuadraticReturn.generators A B))
    (ha : QuadraticReturn A.l) (hb : QuadraticReturn B.l) (hc : QuadraticReturn (A.l * B.l)) :
    V.monodromyDimension z ≤ 3 := by
  obtain ⟨K, hd, hk⟩ := QuadraticReturn.words ha hb hc
  have ht : V.loopSpan z ≤ K := Submodule.span_le.mpr (by
    rintro _ ⟨R, hR, rfl⟩
    exact hk R (h hR))
  have he : V.monodromyDimension z ≤ 4 := (Submodule.finrank_mono ((V.lie_le_loopSpan z).trans ht)).trans hd
  have hh := V.monodromy_dimensions hs z
  omega

end
end ZilberPink.Coordinates

/-!
## Circuits with at most three distinguished letters

Absorb the intervening steps into the distinguished letters by
left multiplication in a subgroup. Traversing the closed circuit
then identifies the product of the first two with the inverse of
the remaining steps.
-/

namespace ZilberPink.Scott.Circuit

open Set

variable {G : Type} [Group G] {S : Subgroup G} {Q : G → Prop}

private theorem compress (hq : ∀ g ∈ S, ∀ a, Q a → Q (g*a)) {n : ℕ}
    (f : Fin (n+1) → G) (b : Fin n → ℕ) (h₀ : f 0 = 1)
    (h : ∀ i : Fin n, let t := (f i.castSucc)⁻¹ * f i.succ
      t ∈ S ∨ 0 < b i ∧ Q t) :
    ∃ (l : List G) (g : G), g ∈ S ∧ l.length ≤ ∑ i, b i ∧ (∀ a ∈ l, Q a) ∧
      l.prod * g = f (Fin.last n) ∧
      ∀ H : Subgroup G, S ≤ H → (∀ a ∈ l, a ∈ H) → ∀ i, f i ∈ H := by
  induction n with
  | zero =>
    refine ⟨[], 1, S.one_mem, by simp, by simp, by simp [h₀], ?_⟩
    intro H _ _ i
    rw [Fin.eq_zero i, h₀]
    exact H.one_mem
  | succ n ih =>
    obtain ⟨l, g, hg, hn, hl, he, hs⟩ := ih (fun i => f i.castSucc) (fun i => b i.castSucc)
      h₀ (fun i => h i.castSucc)
    let t := (f (Fin.last n).castSucc)⁻¹ * f (Fin.last (n+1))
    have ht : l.prod * g * t = f (Fin.last (n+1)) := by
      unfold t
      rw [he, mul_inv_cancel_left]
    have hH (H : Subgroup G) (hS : S ≤ H) (hL : ∀ a ∈ l, a ∈ H) (ht : t ∈ H) :
        ∀ i, f i ∈ H := by
      intro i
      refine Fin.lastCases ?_ (hs H hS hL) i
      have he' : f (Fin.last (n+1)) = f (Fin.last n).castSucc * t := by simp [t]
      rw [he']
      exact H.mul_mem (hs H hS hL _) ht
    rw [Fin.sum_univ_castSucc]
    rcases h (Fin.last n) with hm | ⟨hp, hm⟩
    · exact ⟨l, g*t, S.mul_mem hg hm, by omega, hl, (mul_assoc ..).symm.trans ht,
        fun H hS hL => hH H hS hL (hS hm)⟩
    refine ⟨l ++ [g*t], 1, S.one_mem, by simp only [List.length_append, List.length_singleton]; omega,
      ?_, by simpa only [List.prod_append, List.prod_singleton, mul_one, mul_assoc] using ht, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hl a ha
      rw [List.mem_singleton.mp ha]
      exact hq g hg t hm
    intro H hS hL
    apply hH H hS (fun a ha => hL a (List.mem_append.mpr (.inl ha)))
    exact (H.mul_mem_cancel_left (hS hg)).mp (hL (g*t) (by simp))

private theorem pad {l : List G} (hl : l.length ≤ 3) (hq : ∀ a ∈ l, Q a) (h₁ : Q 1) :
    ∃ A B C : G, Q A ∧ Q B ∧ Q C ∧ l.prod = A*B*C ∧ ∀ a ∈ l, a = A ∨ a = B ∨ a = C := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩
  · exact ⟨1, 1, 1, h₁, h₁, h₁, by simp, by simp⟩
  · exact ⟨a, 1, 1, hq a (by simp), h₁, h₁, by simp, by simp⟩
  · exact ⟨a, b, 1, hq a (by simp), hq b (by simp), h₁, by simp, by simp⟩
  · exact ⟨a, b, c, hq a (by simp), hq b (by simp), hq c (by simp), by simp [mul_assoc], by simp⟩
  simp only [List.length_cons] at hl
  omega

theorem three_letters {F : Type} [Group F] {n : ℕ} {a : Fin n → F}
    (c : Circuit a) (ρ : F →* G) (h₁ : Q 1) (hi : ∀ u, Q u → Q u⁻¹)
    (hq : ∀ g ∈ S, ∀ u, Q u → Q (g*u)) (b : Fin n → ℕ) (hb : ∑ i, b i ≤ 3)
    (h : ∀ i, ρ (a i) ∈ S ∨ 0 < b i ∧ Q (ρ (a i))) :
    ∃ A B : G, Q A ∧ Q B ∧ Q (A * B) ∧
      (⊤ : Subgroup F).map ρ ≤ Subgroup.closure ({A, B} ∪ (S : Set G)) := by
  let f := ρ ∘ c.stops
  have ht (i : Fin n) : (f i.castSucc)⁻¹ * f i.succ ∈ S ∨
      0 < b i ∧ Q ((f i.castSucc)⁻¹ * f i.succ) := by
    rcases c.step i with he | he
    · simpa only [f, Function.comp_apply, he, map_mul, inv_mul_cancel_left] using h i
    have hu : (f i.castSucc)⁻¹ * f i.succ = (ρ (a i))⁻¹ := by
      simp only [f, Function.comp_apply, he, map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    rw [hu]
    exact (h i).imp S.inv_mem (fun k => ⟨k.1, hi _ k.2⟩)
  obtain ⟨l, g, hg, hn, hl, he, hs⟩ := compress hq f b (by simp [f, c.start]) ht
  obtain ⟨A, B, C, hA, hB, hC, hprod, hmem⟩ := pad (hn.trans hb) hl h₁
  have he' : A * B * (C * g) = 1 := by
    simpa only [f, Function.comp_apply, c.finish, map_one, hprod, mul_assoc] using he
  have hc : A * B = g⁻¹ * C⁻¹ := by rw [eq_inv_of_mul_eq_one_left he', mul_inv_rev]
  refine ⟨A, B, hA, hB, hc.symm ▸ hq _ (S.inv_mem hg) _ (hi _ hC), ?_⟩
  let H := Subgroup.closure ({A, B} ∪ (S : Set G))
  have hS : S ≤ H := fun _ hu => Subgroup.subset_closure (.inr hu)
  have ha : A ∈ H := Subgroup.subset_closure (.inl (by simp))
  have hb' : B ∈ H := Subgroup.subset_closure (.inl (by simp))
  have hd : C ∈ H := by
    apply (H.mul_mem_cancel_right (hS hg)).mp
    rw [eq_inv_of_mul_eq_one_right he']
    exact H.inv_mem (H.mul_mem ha hb')
  have hL (a) (hu : a ∈ l) : a ∈ H := by
    rcases hmem a hu with rfl | rfl | rfl <;> assumption
  rw [← c.generates, MonoidHom.map_closure, ← range_comp]
  exact (Subgroup.closure_le _).mpr (range_subset_iff.mpr (hs H hS hL))

end ZilberPink.Scott.Circuit

/-!
## Three nonscalar quadratic meridian returns

One representative per place suffices. Include infinity in the
count. The meridian circuit generates monodromy and supplies the
quadratic equation for the product. Scalar returns elsewhere are
allowed, with no restriction on the rank or on the punctures.
-/

namespace ZilberPink.Coordinates

open Matrix Set
noncomputable section

variable {r : ℕ} {A B C : Mat r} {z : ℂ}

theorem QuadraticReturn.one : QuadraticReturn (1 : Mat r) :=
  ⟨0, 1, one_ne_zero, by simp⟩

theorem QuadraticReturn.smul (h : QuadraticReturn A) (hz : z ≠ 0) : QuadraticReturn (z • A) := by
  obtain ⟨a, b, hb, he⟩ := h
  refine ⟨z*a, z*z*b, mul_ne_zero (mul_ne_zero hz hz) hb, ?_⟩
  simp only [smul_mul_assoc, mul_smul_comm, he, smul_add, smul_smul]
  simp only [← mul_assoc, mul_right_comm z a z]

/-- For an invertible matrix the constant coefficient of a given
quadratic relation need not be tested. -/
theorem QuadraticReturn.of_equation {a b : ℂ} (hA : A.det ≠ 0)
    (he : A*A = a • A + b • (1 : Mat r)) : QuadraticReturn A := by
  by_cases hb : b = 0
  · have hu := isUnit_iff_ne_zero.mpr hA
    have h : A = a • (1 : Mat r) := by
      apply ((isUnit_iff_isUnit_det A).mpr hu).mul_right_cancel
      rw [he, hb, zero_smul, add_zero, smul_mul_assoc, one_mul]
    by_cases ha : a = 0
    · rw [ha, zero_smul] at h
      have ht := A.mul_nonsing_inv hu
      rw [h, zero_mul] at ht
      rw [h, ht]
      exact QuadraticReturn.one
    rw [h]
    exact QuadraticReturn.one.smul ha
  exact ⟨a, b, hb, he⟩

theorem QuadraticReturn.conj (h : QuadraticReturn A) (hB : B * C = 1) (hC : C * B = 1) :
    QuadraticReturn (B * A * C) := by
  obtain ⟨a, b, hb, he⟩ := h
  refine ⟨a, b, hb, ?_⟩
  calc
    _ = B * (A*A) * C := by
      simp only [mul_assoc, show C * (B * (A*C)) = A*C by rw [← mul_assoc, hC, one_mul]]
    _ = _ := by rw [he, mul_add, add_mul, mul_smul_comm, mul_smul_comm, mul_one,
      smul_mul_assoc, smul_mul_assoc, hB]

private def scalars (r : ℕ) : Subgroup (RationalChange r) where
  carrier := {g | ∃ c : ℂ, c ≠ 0 ∧ g.l = c • (1 : Mat r)}
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  mul_mem' := by
    rintro g h ⟨a, ha, e⟩ ⟨b, hb, f⟩
    refine ⟨a*b, mul_ne_zero ha hb, ?_⟩
    rw [RationalChange.mul_l, e, f, smul_mul_assoc, one_mul, smul_smul]
  inv_mem' := by
    rintro g ⟨a, ha, e⟩
    have he := g.lv
    rw [e, smul_mul_assoc, one_mul] at he
    exact ⟨a⁻¹, inv_ne_zero ha, by rw [RationalChange.inv_l, ← he, inv_smul_smul₀ ha]⟩

namespace Variation

open AffineLine RiemannCover.Inertia PathCover

variable {P : Finset ℂ} (V : Variation (model P) r) (x : Space P)

/-- Choose one based meridian at each finite puncture and at infinity.
Require a scalar return except at up to three places where a specified
test on the return also suffices. -/
def ScalarExceptThree (test : Mat r → Prop) : Prop :=
  ∃ T : Finset (Option ℂ), T.card ≤ 3 ∧ ∀ b ∈ puncturePlaces P,
    ∃ g : FundamentalGroup (punctured P) (planePoint x), Meridian b g ∧
      let A := V.loopMatrices (classicalLine P) (planePoint x) g
      (∃ c : ℂ, c ≠ 0 ∧ A = c • (1 : Mat r)) ∨ b ∈ T ∧ test A

private theorem circuit_entry {n : ℕ} (c : MeridianCircuit (planePoint x) n) (i : Fin n) :
    (V.loopChange x (circuitLoop c i)).l = V.loopMatrices (classicalLine P) (planePoint x) (c.loop i) := by
  let B : ModelObj := ⟨Space P, 2, model P, smooth P⟩
  rw [loopChange_left (A := B)]
  let e := MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)
  rw [← planeLoops_matrix, show planeLoops x (circuitLoop c i) = c.loop i from e.apply_symm_apply _]

private theorem quadratic_entries (h : V.ScalarExceptThree x QuadraticReturn)
    (c : MeridianCircuit (planePoint x) (P.card+1)) :
    ∃ b : Fin (P.card+1) → ℕ, ∑ i, b i ≤ 3 ∧ ∀ i,
      V.loopChange x (circuitLoop c i) ∈ scalars r ∨
        0 < b i ∧ QuadraticReturn (V.loopChange x (circuitLoop c i)).l := by
  classical
  obtain ⟨T, hT, h⟩ := h
  let S := scalars r
  let Q := fun g : RationalChange r => QuadraticReturn g.l
  let b := fun i => if c.place i ∈ T then 1 else 0
  have hb : ∑ i, b i ≤ 3 := by
    let D := Finset.univ.filter fun i => c.place i ∈ T
    have he : D.image c.place ⊆ T := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hi).2
    have hd := (Finset.card_le_card he).trans hT
    rw [Finset.card_image_of_injective _ c.distinct] at hd
    simpa only [b, Finset.sum_boole, Nat.cast_id] using hd

  have ht (i : Fin (P.card+1)) :
      V.loopChange x (circuitLoop c i) ∈ S ∨ 0 < b i ∧ Q (V.loopChange x (circuitLoop c i)) := by
    have hp : c.place i ∈ puncturePlaces P := by
      rw [← circuit_places c]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨g, hg, ha⟩ := h (c.place i) hp
    obtain ⟨u, he⟩ := MeridianOrbit.same_place (c.meridian i) hg
    let ρ := V.loopMatrices (classicalLine P) (planePoint x)
    have he' : (V.loopChange x (circuitLoop c i)).l = ρ u * ρ g * ρ u⁻¹ := by
      rw [circuit_entry, he, map_mul, map_mul]
    have hu : ρ u * ρ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rcases ha with ⟨w, hw, ha⟩ | ⟨hb, ha⟩
    · left
      refine ⟨w, hw, ?_⟩
      rw [he', show ρ g = w • (1 : Mat r) from ha, mul_smul_comm, mul_one, smul_mul_assoc, hu]
    refine .inr ⟨by simp [b, hb], ?_⟩
    change QuadraticReturn (V.loopChange x (circuitLoop c i)).l
    rw [he']
    exact ha.conj hu (by rw [← map_mul, inv_mul_cancel, map_one])

  exact ⟨b, hb, ht⟩

theorem monodromyDimension_of_quadratic_meridians (h : V.ScalarExceptThree x QuadraticReturn) :
    V.monodromyDimension x ≤ 3 := by
  classical
  obtain ⟨c⟩ := Scott.exists_meridianCircuit (planePoint x)
  let S := scalars r
  let Q := fun g : RationalChange r => QuadraticReturn g.l
  obtain ⟨b, hb, ht⟩ := V.quadratic_entries x h c
  have hi (u : RationalChange r) (hu : Q u) : Q u⁻¹ := hu.inverse u.lv u.vl
  have hq (g : RationalChange r) (hg : g ∈ S) (u : RationalChange r) (hu : Q u) : Q (g*u) := by
    obtain ⟨z, hz, he⟩ := hg
    change QuadraticReturn (g.l * u.l)
    rw [he, smul_mul_assoc, one_mul]
    exact hu.smul hz

  obtain ⟨A, B, hA, hB, hC, hG⟩ := (modelCircuit c).three_letters (V.loopChange x)
    (S := S) (Q := Q) QuadraticReturn.one hi hq b hb ht
  rw [V.loopChange_top] at hG
  apply V.monodromyDimension_of_quadratic (smooth P) x _ hA hB hC
  refine hG.trans (Subgroup.closure_mono ?_)
  rintro g (hg | ⟨z, _, he⟩)
  · exact .inl hg
  exact .inr ⟨z, he⟩

/-- No bound on the fixed part and no assumptions on the puncture
coordinates or the torsion of the level. -/
theorem quadratic_meridians_every_level (h : V.ScalarExceptThree x QuadraticReturn)
    {y : Space P} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup y ≤ Γ)
    (hl : V.DomainLevel (smooth P) y Γ) :
    V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ ∧ V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.small_monodromy_every_level (smooth P) hΓ hl (V.monodromyDimension_of_quadratic_meridians x h)

theorem finiteOptima_of_quadratic_meridians (h : V.ScalarExceptThree x QuadraticReturn) :
    V.FiniteOptima :=
  V.finiteOptima_of_orbitSpread
    (V.spread_of_small_monodromy (smooth P) x (V.monodromyDimension_of_quadratic_meridians x h))

open DomainQuotient in
/-- The proper-map BKU conclusion includes the singularity condition. -/
theorem quadratic_meridians_bku (h : V.ScalarExceptThree x QuadraticReturn)
    {y : Space P} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup y ≤ Γ)
    (hl : V.DomainLevel (smooth P) y Γ) (hp : IsProperMap (V.hodgePeriodMap hg (smooth P))) :
    FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ Set.univ := by
  rw [BKU.atypical_eq V hg (smooth P) hl hp, V.atypicalBySheaf_eq,
    V.atypicalByDimension_eq (smooth P) hg hl]
  exact (V.quadratic_meridians_every_level x h hg hl).2.2.2

end Variation
end
end ZilberPink.Coordinates

/-!
## Three projectively unipotent returns

With no three consecutive Hodge labels, a nonscalar return
may be projectively unipotent instead of explicitly quadratic.
This includes arbitrary-rank systems with Hodge width one.
-/

namespace ZilberPink.Coordinates

open Matrix
open private geometric_unit from ZilberPink.Monodromy.Width
noncomputable section

variable {r : ℕ} {A : Mat r}

theorem Width.noRun_of_width {a : Fin r → ℤ} {k : ℕ}
    (h : ∀ i j, a i < a j + k) : Width.NoRun a k := by
  intro p
  by_cases hp : p ∈ Set.range a
  · obtain ⟨j, rfl⟩ := hp
    exact ⟨k, le_rfl, fun ⟨i, hi⟩ => (h i j).ne hi⟩
  exact ⟨0, Nat.zero_le _, by simpa only [Nat.cast_zero, add_zero] using hp⟩

/-- A scalar multiple which is unipotent inherits the nilpotence
bound of any positive unipotent power. -/
theorem Width.scalar_power {m k : ℕ} {z : ℂ} (hm : 0 < m)
    (hk : (A^m-1)^k = 0) (hu : IsNilpotent (z • A - 1)) : (z • A - 1)^k = 0 := by
  by_cases hr : r = 0
  · subst r; exact Subsingleton.elim _ _
  let B := z • A
  let G := ∑ i ∈ Finset.range m, B^i
  have hG : IsUnit G := geometric_unit hu hm
  have he : (B-1)*G = B^m-1 := mul_geom_sum ..
  have hc : Commute (B-1) G := he.trans (geom_sum_mul ..).symm
  have hn : IsNilpotent (B^m-1) := by
    obtain ⟨n, hn⟩ := hu
    exact ⟨n, by rw [← he, hc.mul_pow, show (B-1)^n = 0 from hn, zero_mul]⟩
  have ht (T : Mat r) (hT : IsNilpotent (T-1)) : T.trace = (r:ℂ) := by
    have h := (Matrix.isNilpotent_trace_of_isNilpotent hT).eq_zero
    simpa only [trace_sub, trace_one, Fintype.card_fin, sub_eq_zero] using h

  have hz : z^m = 1 := by
    have hh := ht _ hn
    rw [show B = z • A from rfl, smul_pow, trace_smul, smul_eq_mul, ht (A^m) ⟨k, hk⟩] at hh
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hr : (r:ℂ) ≠ 0) (hh.trans (one_mul _).symm)
  have hb : B^m = A^m := by simp only [B, smul_pow, hz, one_smul]
  change (B-1)^k = 0
  apply (hG.pow k).mul_right_cancel
  rw [← hc.mul_pow, he, hb, hk, zero_mul]

theorem QuadraticReturn.of_square_zero (h : (A-1)^2 = 0) : QuadraticReturn A := by
  refine ⟨2, -1, neg_ne_zero.mpr one_ne_zero, ?_⟩
  apply sub_eq_zero.mp
  rw [pow_two, sub_mul, mul_sub, mul_one, one_mul] at h
  convert h using 1
  module

theorem QuadraticReturn.of_scalar_unipotent {z : ℂ} (hz : z ≠ 0)
    (hu : IsNilpotent (z • A - 1)) {m : ℕ} (hm : 0 < m) (hk : (A^m-1)^2 = 0) :
    QuadraticReturn A := by
  have h := QuadraticReturn.of_square_zero (Width.scalar_power hm hk hu)
  simpa only [inv_smul_smul₀ hz] using h.smul (inv_ne_zero hz)

namespace Variation

open AffineLine RiemannCover.Inertia PathCover

variable {P : Finset ℂ} (V : Variation (model P) r) (x : Space P)

theorem meridian_scalar_unipotent {u : punctured P} {g : FundamentalGroup (punctured P) u}
    {b : Option ℂ} (hg : Meridian b g) {k : ℕ} (hk : Width.NoRun V.label k)
    {z : ℂ} (hu : IsNilpotent (z • V.loopMatrices (classicalLine P) u g - 1)) :
    (z • V.loopMatrices (classicalLine P) u g - 1)^k = 0 := by
  obtain ⟨m, hm, he⟩ := V.meridian_gaps hg hk
  exact Width.scalar_power hm he hu

/-- The three distinguished places may mix the two types of return. -/
theorem quadratic_meridians_of_gaps (hw : Width.NoRun V.label 2)
    (h : V.ScalarExceptThree x (fun A =>
      QuadraticReturn A ∨ ∃ z : ℂ, z ≠ 0 ∧ IsNilpotent (z • A - 1))) :
    V.ScalarExceptThree x QuadraticReturn := by
  obtain ⟨T, hT, h⟩ := h
  refine ⟨T, hT, fun b hb => ?_⟩
  obtain ⟨g, hg, h⟩ := h b hb
  refine ⟨g, hg, ?_⟩
  rcases h with h | ⟨ht, h | ⟨z, hz, hu⟩⟩
  · exact .inl h
  · exact .inr ⟨ht, h⟩
  obtain ⟨m, hm, he⟩ := V.meridian_gaps hg hw
  exact .inr ⟨ht, QuadraticReturn.of_scalar_unipotent hz hu hm he⟩

/-- If the Hodge labels contain no three consecutive integers, a
projectively unipotent test suffices at any distinguished place. -/
theorem unipotent_meridians_every_level (hw : Width.NoRun V.label 2)
    (h : V.ScalarExceptThree x (fun A =>
      QuadraticReturn A ∨ ∃ z : ℂ, z ≠ 0 ∧ IsNilpotent (z • A - 1)))
    {y : Space P} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup y ≤ Γ)
    (hl : V.DomainLevel (smooth P) y Γ) :
    V.FiniteOptima ∧ V.chosenImageNumerical hΓ = ∅ ∧ V.ChosenConclusion hΓ (V.hodgeSingular hΓ) :=
  V.quadratic_meridians_every_level x (V.quadratic_meridians_of_gaps x hw h) hΓ hl

end Variation
end
end ZilberPink.Coordinates

/-!
## Pullback and addition of a period-zero summand

The meridian test can be made before adding any fixed factor,
including one with nontrivial finite monodromy. The pullback base
can have arbitrary dimension.
-/

namespace ZilberPink.Coordinates.Variation

open AffineLine DomainQuotient
noncomputable section

variable {A B : ModelObj} {r s : ℕ}

theorem monodromyDimension_pullback_fixed (V : Variation B.M r) {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (W : Variation A.M s)
    (hw : V.weight = W.weight) (hW : W.data.p (whole A.X) = 0) (x : A.X) :
    ((V.pullback hf).directSum W hw).monodromyDimension x ≤ V.monodromyDimension (f x) := by
  let U : Variation (A.product B).M (r+s) := W.productSum V hw
  let hg := A.M.regular_id.segreMk hf
  have h := Submodule.finrank_mono (U.lie_monodromy_pullback_le (A := A) (B := A.product B) hg x)
  change ((V.pullback hf).directSum W hw).monodromyDimension x ≤
    (W.productSum V hw).monodromyDimension ⟨x, f x⟩ at h
  rw [W.productSum_monodromyDimension] at h
  change _ ≤ V.monodromyDimension (f x) + W.monodromyDimension x at h
  rwa [W.monodromyDimension_zero_of_period_zero x hW, add_zero] at h

/-- The fixed factor is unrestricted by the test on the line. -/
theorem quadratic_meridians_pullback_fixed {P : Finset ℂ} (V : Variation (model P) r) (x : Space P)
    (h : V.ScalarExceptThree x QuadraticReturn) {f : A.X → Space P}
    (hf : A.M.RegularInCharts (model P) f) (W : Variation A.M s)
    (hw : V.weight = W.weight) (hW : W.data.p (whole A.X) = 0) :
    let U := (V.pullback hf).directSum W hw
    U.FiniteOptima ∧ ∀ (y : A.X) (Γ : Subgroup (RationalChange (r+s)))
      (hg : U.monodromyGroup y ≤ Γ), U.DomainLevel A.smooth y Γ →
      U.chosenImageNumerical hg = ∅ ∧ U.ChosenConclusion hg (U.hodgeSingular hg) ∧
      (IsProperMap (U.hodgePeriodMap hg A.smooth) →
        FiniteLocus (BKU.atypical U hg) ∧ ZilberPink.locus (BKU.atypical U hg) ≠ Set.univ) := by
  intro U
  let B : ModelObj := ⟨Space P, 2, model P, smooth P⟩
  let z := Classical.arbitrary A.X
  have hd : U.monodromyDimension z ≤ 3 :=
    (V.monodromyDimension_pullback_fixed (B := B) hf W hw hW z).trans
      ((V.monodromyDimension_constant (A := B) (f z) x).le.trans (V.monodromyDimension_of_quadratic_meridians x h))
  refine ⟨U.finiteOptima_of_orbitSpread (U.spread_of_small_monodromy A.smooth z hd), fun y Γ hg hl => ?_⟩
  obtain ⟨_, he, hc⟩ := U.small_monodromy_every_level A.smooth hg hl hd
  refine ⟨he, hc, fun hp => ?_⟩
  rw [BKU.atypical_eq U hg A.smooth hl hp, U.atypicalBySheaf_eq, U.atypicalByDimension_eq A.smooth hg hl]
  exact hc.2

end
end ZilberPink.Coordinates.Variation

/-!
## Neat monodromy excludes a moving example on the punctured line

All three distinguished meridians are now unipotent. If their
returns are quadratic, the differences from the identity of two
generators anticommute. Every return has the trace of the identity.
Semisimplicity then makes the entire monodromy group trivial.
-/

namespace ZilberPink.Coordinates

open Matrix Set
noncomputable section
variable {r : ℕ}

private theorem unipotent_square {T : Mat r} (hq : QuadraticReturn T)
    (hu : IsNilpotent (T-1)) : (T-1)*(T-1) = 0 := by
  by_cases hr : r = 0
  · subst r; exact Subsingleton.elim _ _
  obtain ⟨a, b, _, he⟩ := hq
  let N := T-1
  have h : N*N = (a-2) • N + (a+b-1) • (1 : Mat r) := by
    dsimp [N]
    rw [sub_mul, mul_sub, mul_one, one_mul, he]
    module
  have hn : N.trace = 0 := (isNilpotent_trace_of_isNilpotent hu).eq_zero
  have hm : (N*N).trace = 0 := by
    rw [←pow_two]
    exact (isNilpotent_trace_of_isNilpotent (hu.pow_of_pos (by decide : (2 : ℕ) ≠ 0))).eq_zero
  rw [h, trace_add, trace_smul, trace_smul, hn, smul_zero, zero_add, trace_one,
    Fintype.card_fin, smul_eq_mul] at hm
  rw [(mul_eq_zero.mp hm).resolve_right (Nat.cast_ne_zero.mpr hr), zero_smul, add_zero] at h
  change N*N = 0
  by_cases ha : a-2 = 0
  · rw [h, ha, zero_smul]
  have hp (k : ℕ) : N^(k+1) = (a-2)^k • N := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_assoc, h, smul_smul, pow_succ]
  obtain ⟨k, hk⟩ := hu
  have he' : (a-2)^k • N = 0 := by rw [←hp k, pow_succ, show N^k = 0 from hk, zero_mul]
  rw [(smul_eq_zero.mp he').resolve_left (pow_ne_zero k ha), zero_mul]

private def shortReturn (A : RationalChange r) : Prop := (A.l-1)*(A.l-1) = 0

private theorem short_inverse {A : RationalChange r} (h : shortReturn A) : A.v = 1-(A.l-1) := by
  have he : (1-(A.l-1))*A.l = 1 := by
    calc
      _ = 1-(A.l-1)*(A.l-1) := by noncomm_ring
      _ = 1 := by rw [h, sub_zero]
  calc
    _ = ((1-(A.l-1))*A.l)*A.v := by rw [he, one_mul]
    _ = _ := by rw [mul_assoc, A.lv, mul_one]

private theorem short_inverse_closed {A : RationalChange r} (h : shortReturn A) :
    shortReturn A⁻¹ := by
  change (A.v-1)*(A.v-1) = 0
  rw [short_inverse h, sub_sub_cancel_left, neg_mul_neg]
  exact h

private theorem anti_short {A B : RationalChange r} (ha : shortReturn A) (hb : shortReturn B)
    (hc : shortReturn (A*B)) : (B.l-1)*(A.l-1) = -((A.l-1)*(B.l-1)) := by
  have h := short_inverse hc
  change B.v*A.v = 1-(A.l*B.l-1) at h
  rw [short_inverse ha, short_inverse hb] at h
  apply eq_neg_of_add_eq_zero_left
  calc
    _ = (1-(B.l-1))*(1-(A.l-1))-(1-(A.l*B.l-1)) := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr h

private theorem short_trace {A B : RationalChange r} (ha : shortReturn A) (hb : shortReturn B)
    (hc : shortReturn (A*B)) (R : RationalChange r) (hR : R ∈ Subgroup.closure {A, B}) :
    R.l.trace = (1 : Mat r).trace := by
  let N := A.l - 1
  let M := B.l - 1
  have hN : N*N = 0 := ha
  have hM : M*M = 0 := hb
  have hMN : M*N = -(N*M) := anti_short ha hb hc
  have hNMN : N*M*N = 0 := by rw [mul_assoc, hMN, mul_neg, ←mul_assoc, hN, zero_mul, neg_zero]
  have hNMM : N*M*M = 0 := by rw [mul_assoc, hM, mul_zero]
  let P (X : Mat r) := X.trace = (1 : Mat r).trace ∧ (N*X).trace = 0 ∧
    (M*X).trace = 0 ∧ (N*M*X).trace = 0
  have he (X : Mat r) (h : X*X = 0) : X.trace = 0 :=
    (isNilpotent_trace_of_isNilpotent ⟨2, by rwa [pow_two]⟩).eq_zero
  have h₀ : P 1 := by
    simp only [P, mul_one, true_and]
    exact ⟨he N hN, he M hM, he _ (by rw [←mul_assoc, hNMN, zero_mul])⟩
  have step (z : ℂ) (C : RationalChange r) (hC : C ∈ ({A, B} : Set _)) (X : Mat r) (hx : P X) :
      P ((1+z • (C.l-1))*X) := by
    rcases hC with rfl | rfl
    · change P ((1+z • N)*X)
      simp only [P, add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, ←mul_assoc,
        hN, hMN, hNMN, neg_mul, zero_mul, smul_zero, trace_add, trace_smul, trace_neg,
        hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, neg_zero, add_zero, and_self]
    · change P ((1+z • M)*X)
      simp only [P, add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm, ←mul_assoc,
        hM, hNMM, zero_mul, smul_zero, trace_add, trace_smul,
        hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, add_zero, and_self]
  have hp : P R.l := by
    refine Subgroup.closure_induction_left (p := fun g _ => P g.l) h₀ ?_ ?_ hR
    · intro g hg X _ hX
      simpa [RationalChange.mul_l, add_comm] using step 1 g hg X.l hX
    intro g hg X _ hX
    have hu : shortReturn g := by rcases hg with rfl | rfl <;> assumption
    rw [RationalChange.mul_l, RationalChange.inv_l, short_inverse hu]
    simpa only [neg_one_smul, sub_eq_add_neg] using step (-1) g hg X.l hX
  exact hp.1

namespace Variation

open AffineLine RiemannCover.Inertia PathCover

variable {P : Finset ℂ} (V : Variation (model P) r) (x : Space P)

/-- Neatness is needed only for the actual monodromy group. -/
theorem quadratic_meridians_neat (h : V.ScalarExceptThree x QuadraticReturn)
    (hn : NeatLevel (V.monodromyGroup x)) :
    V.monodromyGroup x = ⊥ ∧ V.data.p (whole (Space P)) = 0 := by
  obtain ⟨c⟩ := Scott.exists_meridianCircuit (planePoint x)
  obtain ⟨b, hb, ht⟩ := V.quadratic_entries x h c
  have hu (i : Fin (P.card+1)) :
      V.loopChange x (circuitLoop c i) ∈ (⊥ : Subgroup _) ∨
        0 < b i ∧ shortReturn (V.loopChange x (circuitLoop c i)) := by
    let e := V.loopChange x (circuitLoop c i)
    obtain ⟨m, hm, he⟩ := quasiUnipotent_meridian V (circuitLoop_meridian c i)
    have hg : e ∈ V.monodromyGroup x := by
      rw [← V.loopChange_top]
      exact ⟨_, Subgroup.mem_top _, rfl⟩
    have hv : IsNilpotent (e.l-1) := hn.unipotent hg hm ⟨r, he⟩
    rcases ht i with ⟨z, _, hz⟩ | ⟨hi, hq⟩
    · left
      apply Subgroup.mem_bot.mpr
      apply RationalChange.eq_of_left_eq
      change e.l = 1
      by_cases hr : r = 0
      · subst r; exact Subsingleton.elim _ _
      have hs := (isNilpotent_trace_of_isNilpotent hv).eq_zero
      change e.l = z • (1 : Mat r) at hz
      rw [hz, trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin, sub_eq_zero] at hs
      have hz' : z = 1 := mul_right_cancel₀ (Nat.cast_ne_zero.mpr hr) (hs.trans (one_mul _).symm)
      rw [hz, hz', one_smul]
    exact .inr ⟨hi, unipotent_square hq hv⟩
  obtain ⟨A, B, hA, hB, hC, hG⟩ := (modelCircuit c).three_letters (V.loopChange x)
    (S := ⊥) (Q := shortReturn) (by simp [shortReturn]) (fun _ h => short_inverse_closed h)
    (by simp) b hb hu
  rw [V.loopChange_top] at hG
  have he (g) (hg : g ∈ V.monodromyGroup x) : g.l.trace = (1 : Mat r).trace := by
    apply short_trace hA hB hC g
    refine (Subgroup.closure_le _).mpr ?_ (hG hg)
    exact union_subset Subgroup.subset_closure (show (⊥ : Subgroup _) ≤ _ from bot_le)
  have h₀ : V.monodromyGroup x = ⊥ := by
    apply le_bot_iff.mp
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply RationalChange.eq_of_left_eq
    apply sub_eq_zero.mp
    apply V.monodromy_trace_separates (smooth P) x
    · exact Submodule.sub_mem _ (Submodule.subset_span ⟨g, hg, rfl⟩)
        (Submodule.subset_span ⟨1, (V.monodromyGroup x).one_mem, rfl⟩)
    intro u hu
    rw [RationalChange.one_l, sub_mul, one_mul, trace_sub, ←RationalChange.mul_l,
      he _ ((V.monodromyGroup x).mul_mem hg hu), he _ hu, sub_self]
  exact ⟨h₀, V.period_eq_zero_of_finite_monodromy_smooth (smooth P) (z := x) (by simp [h₀])⟩

open DomainQuotient in
/-- On the original punctured line the three-return criterion and
properness together exclude neat levels. -/
theorem quadratic_meridians_not_proper (h : V.ScalarExceptThree x QuadraticReturn)
    {y : Space P} {Γ : Subgroup (RationalChange r)} (hg : V.monodromyGroup y ≤ Γ) (hn : NeatLevel Γ) :
    ¬IsProperMap (V.hodgePeriodMap hg (smooth P)) := by
  intro hp
  have hz := (V.quadratic_meridians_neat x h ((hn.mono hg).change_point x)).2
  let f := V.hodgePeriodMap hg (smooth P)
  have he : f ⁻¹' {f ((model P).point y)} = univ := by
    apply eq_univ_of_forall
    intro t
    apply mem_singleton_iff.mpr
    apply Subtype.ext
    apply PolarizedQuotient.forget_injective Γ
    change PolarizedQuotient.forget Γ (V.polarizedPeriodMap hg t) =
      PolarizedQuotient.forget Γ (V.polarizedPeriodMap hg ((model P).point y))
    simp only [V.forget_polarizedPeriodMap]
    exact V.chosenPeriodMap_eq_of_period_zero hg (smooth P) hz _ _
  have hc : IsCompact (univ : Set (model P).Points) := he ▸ hp.isCompact_preimage isCompact_singleton
  let g := fun t => ((classicalLine P).symm t).val
  have hd : Continuous g := continuous_subtype_val.comp (classicalLine P).symm.continuous
  apply ((hc.image hd).union P.finite_toSet.isCompact).ne_univ
  apply eq_univ_of_forall
  intro z
  by_cases ht : z ∈ P
  · exact Or.inr ht
  exact Or.inl ⟨classicalLine P ⟨z, ht⟩, mem_univ _, rfl⟩

end Variation

end
end ZilberPink.Coordinates

/-!
## Proper period maps on a punctured line

An infinite-order meridian forces escape from every compact subset
of the period quotient. Testing every omitted place includes infinity.
For the quadratic criterion, a nonscalar projectively unipotent return
has infinite order.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Set Filter DomainQuotient Energy.Hermitian AffineLine PlaneVariation PathCover RiemannCover.Inertia
open scoped Topology
open private classical_line around_reverse from ZilberPink.Monodromy.Width
noncomputable section

variable {r : ℕ} {P : Finset ℂ} (V : Variation (model P) r)
    {y : Space P} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup y ≤ Γ) (hl : V.DomainLevel (smooth P) y Γ)
    {K : Set (DomainQuotient Γ (V.hodgeDomain y))}

private theorem infinite_turn {u v : (model P).Points} (η : Path u v) (γ : Path v v)
    (h : ¬ IsOfFinOrder (V.transportChange ((η.trans γ).trans η.symm)).l) :
    ¬ IsOfFinOrder (V.transportChange γ) := by
  intro ht
  let e := MulAut.conj (V.transportChange η)⁻¹
  have he := (Function.Injective.isOfFinOrder_iff (f := e.toMonoidHom) e.injective).mpr ht
  change IsOfFinOrder ((V.transportChange η)⁻¹ * V.transportChange γ * (V.transportChange η)⁻¹⁻¹) at he
  rw [inv_inv] at he
  obtain ⟨m, hm, he⟩ := he.exists_pow_eq_one
  apply h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
  simpa only [transportChange_trans_mul, transportChange_symm, mul_assoc, RationalChange.pow_l,
    RationalChange.one_l] using congrArg RationalChange.l he

include hl in
private theorem escape_turn {u : (model P).Points} (γ : Path u u)
    {f : ℂ → Space P} {p : ℂ} {a R : ℝ} (hf : ∀ t ∈ finiteEnd p R, (model P).HolomorphicCurveAt f t)
    (ha : 0 < a) (hR : a < R) (hγ : ∀ t, γ t = (model P).point (f (around p a t.val)))
    (ho : ¬ IsOfFinOrder (V.transportChange γ)) (hK : IsCompact K) :
    ∀ᶠ t in 𝓝[≠] p, V.hodgePeriodMap hg (smooth P) ((model P).point (f t)) ∉ K := by
  have hu : u = (model P).point (f (around p a 0)) := γ.source.symm.trans (hγ 0)
  subst u
  rw [show γ = ProjectiveModel.holomorphicTurn hf ha hR from Path.ext (funext hγ)] at ho
  exact V.escape_of_infiniteOrder (smooth P) hg hl hf ha hR ho hK

include hl in
private theorem escape_meridian {x : punctured P} {b : Option ℂ} {g : FundamentalGroup (punctured P) x}
    (hm : Meridian b g) (ho : ¬ IsOfFinOrder (V.loopMatrices (classicalLine P) x g)) (hK : IsCompact K) :
    let F := V.hodgePeriodMap hg (smooth P) ∘ (model P).point ∘ line P
    match b with
    | some p => ∀ᶠ t in 𝓝[≠] p, F t ∉ K
    | none => ∀ᶠ t in 𝓝[≠] (0:ℂ), F (-t⁻¹) ∉ K := by
  cases b with
  | some p =>
    obtain ⟨R, u, hu, hR, hU, hm⟩ := hm
    obtain ⟨v, η, γ, he, hγ⟩ := peripheralLoop_iff.mp hm
    change g = FundamentalGroup.fromPath (.mk ((η.trans γ).trans η.symm)) at hγ
    rw [hγ, loopMatrices_path, Path.map_trans, Path.map_trans, ←Path.map_symm] at ho
    refine V.escape_turn hg hl _ (fun t ht => line_curve P t (hU ht)) hu hR ?_ (V.infinite_turn _ _ ho) hK
    intro t
    change classicalLine P (γ t) = _
    rw [classical_line, he t]
  | none =>
    obtain ⟨R, u, hR, hu, hU, hm⟩ := hm
    obtain ⟨v, η, γ, he, hγ⟩ := peripheralLoop_iff.mp hm
    change g = FundamentalGroup.fromPath (.mk ((η.trans γ).trans η.symm)) at hγ
    rw [hγ, loopMatrices_path, Path.map_trans, Path.map_trans, ←Path.map_symm] at ho
    let f := fun z : ℂ => line P (-z⁻¹)
    have hf : ∀ z ∈ finiteEnd 0 R⁻¹, (model P).HolomorphicCurveAt f z := by
      intro z hz
      have hz' : 0 < ‖z‖ ∧ ‖z‖ < R⁻¹ := by simpa [finiteEnd] using hz
      have ht : -z⁻¹ ∈ infinityEnd R := by
        change R < ‖-z⁻¹‖
        rw [norm_neg, norm_inv]
        exact (lt_inv_comm₀ hR hz'.1).mpr hz'.2
      exact (line_curve P _ (hU ht)).comp (g := fun w : ℂ => -w⁻¹)
        (analyticAt_id.inv (norm_pos_iff.mp hz'.1)).neg
    let β := γ.map (classicalLine P).continuous
    refine V.escape_turn hg hl β.symm hf (inv_pos.mpr (hR.trans hu))
      ((inv_lt_inv₀ (hR.trans hu) hR).mpr hu) ?_ ?_ hK
    · intro t
      change classicalLine P (γ (unitInterval.symm t)) = _
      rw [classical_line, he, show (unitInterval.symm t).val = 1-t.val from rfl, ←around_reverse]
    rw [transportChange_symm, isOfFinOrder_inv_iff]
    exact V.infinite_turn _ _ ho

include hl in
/-- Arbitrarily many punctures are allowed in the properness criterion. -/
theorem proper_of_infinite_meridians {x : punctured P}
    (h : ∀ b ∈ puncturePlaces P, ∃ g : FundamentalGroup (punctured P) x,
      Meridian b g ∧ ¬ IsOfFinOrder (V.loopMatrices (classicalLine P) x g)) :
    IsProperMap (V.hodgePeriodMap hg (smooth P)) := by
  letI := V.t2Space_domain (smooth P) hg hl
  letI := V.locallyCompactSpace_domain (smooth P) hg hl
  have hc := V.continuous_hodgePeriodMap hg (smooth P)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun K hK => ?_⟩
  let f := (model P).point ∘ line P
  let F := V.hodgePeriodMap hg (smooth P) ∘ f
  let S := {z : ℂ | z ∉ P ∧ F z ∈ K}
  have hS : IsClosed S := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr (by
    intro z hz
    by_cases hp : z ∈ P
    · obtain ⟨g, hm, ho⟩ := h (some z) (by simp [puncturePlaces, hp])
      have he := V.escape_meridian hg hl hm ho hK
      filter_upwards [eventually_nhdsWithin_iff.mp he] with t ht
      exact fun ⟨hu, hv⟩ => ht (fun he => hu (he.symm ▸ hp)) hv
    have hu : F z ∉ K := fun hv => hz ⟨hp, hv⟩
    have ht : ContinuousAt F z := hc.continuousAt.comp (line_curve P z hp).continuousAt
    exact (ht.eventually (hK.isClosed.isOpen_compl.mem_nhds hu)).mono fun _ ha hb => ha hb.2))
  obtain ⟨g, hm, ho⟩ := h none (by simp [puncturePlaces])
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), F (-z⁻¹) ∉ K := V.escape_meridian hg hl hm ho hK
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  have hs : IsCompact S := (isCompact_closedBall (0:ℂ) δ⁻¹).of_isClosed_subset hS (by
    intro z hz
    rw [mem_closedBall_zero_iff]
    by_contra! hu
    have hv : 0 < ‖z‖ := (inv_pos.mpr hδ).trans hu
    have hn : -z⁻¹ ∈ Metric.ball 0 δ := by
      rw [mem_ball_zero_iff, norm_neg, norm_inv]
      exact (inv_lt_comm₀ hv hδ).mpr hu
    have hh := hd hn (neg_ne_zero.mpr (inv_ne_zero (norm_pos_iff.mp hv)))
    simp only [inv_neg, inv_inv, neg_neg] at hh
    exact hh hz.2)
  have he' : V.hodgePeriodMap hg (smooth P) ⁻¹' K = f '' S := by
    ext w
    constructor
    · intro hw
      obtain ⟨u, rfl⟩ := (classicalLine P).surjective w
      rw [classical_line] at hw
      exact ⟨u.val, ⟨u.property, hw⟩, (classical_line u).symm⟩
    rintro ⟨u, hu, rfl⟩
    exact hu.2
  rw [he']
  exact hs.image_of_continuousOn fun z hz => (line_curve P z hz.1).continuousAt.continuousWithinAt

include hl in
/-- Test every puncture, including infinity. Each scaled return must
be nonidentity unipotent. Either a quadratic equation or the gap
condition suffices for the bound on monodromy dimension. -/
theorem quadratic_meridians_proper_bku (x : Space P) (hP : (puncturePlaces P).card ≤ 3)
    (h : ∀ b ∈ puncturePlaces P, ∃ g : FundamentalGroup (punctured P) (planePoint x),
      Meridian b g ∧
        let T := V.loopMatrices (classicalLine P) (planePoint x) g
        (QuadraticReturn T ∨ Width.NoRun V.label 2) ∧
        ∃ c : ℂ, c ≠ 0 ∧ c • T ≠ 1 ∧ IsNilpotent (c • T - 1)) :
    IsProperMap (V.hodgePeriodMap hg (smooth P)) ∧
      FiniteLocus (BKU.atypical V hg) ∧ ZilberPink.locus (BKU.atypical V hg) ≠ Set.univ := by
  let ρ := V.loopMatrices (classicalLine P) (planePoint x)
  have hq : V.ScalarExceptThree x QuadraticReturn := by
    refine ⟨_, hP, fun b hb => ?_⟩
    obtain ⟨g, hm, ht, c, hc, _, hu⟩ := h b hb
    refine ⟨g, hm, .inr ⟨hb, ?_⟩⟩
    rcases ht with ht | ht
    · exact ht
    obtain ⟨m, hm, he⟩ := V.meridian_gaps hm ht
    exact QuadraticReturn.of_scalar_unipotent hc hu hm he
  have hp : IsProperMap (V.hodgePeriodMap hg (smooth P)) := by
    apply V.proper_of_infinite_meridians hg hl (x := planePoint x)
    intro b hb
    obtain ⟨g, hm, _, c, _, hc, hu⟩ := h b hb
    refine ⟨g, hm, fun ho => ?_⟩
    obtain ⟨m, hm, he⟩ := ho.exists_pow_eq_one
    have ht : (ρ g ^ m - 1)^1 = 0 := by rw [show ρ g ^ m = 1 from he, sub_self, pow_one]
    have he' := Width.scalar_power hm ht hu
    rw [pow_one, sub_eq_zero] at he'
    exact hc he'
  exact ⟨hp, V.quadratic_meridians_bku x hq hg hl hp⟩

end
end ZilberPink.Coordinates.Variation
