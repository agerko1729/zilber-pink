import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.DefinedOverAlgebraics
import ZilberPink.MarkingSystem

/-!
# Polynomial relations and regular functions in a local chart

If every polynomial over the algebraic numbers vanishing at the central
tuple vanishes locally, regular functions over the same field inherit
this property. Apply this to the entries of a linear system. When the
chart has finitely many coordinates, all relations at the center hold
on a single neighborhood by finite generation of the vanishing ideal.
-/

namespace ZilberPink.Coordinates

open Filter MvPolynomial
open scoped Topology

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

variable {d : ℕ} {I J L : Type}

/-- Every algebraic-coefficient polynomial vanishing on the tuple at
the center vanishes on the germ of the tuple. -/
def AlgebraicRelationsPersist (z : Vec d → I → ℂ) : Prop :=
  ∀ p : MvPolynomial I K, eval₂ ι (z 0) p = 0 →
    ∀ᶠ t in 𝓝 (0 : Vec d), eval₂ ι (z t) p = 0

/-- A ratio of polynomials over the algebraic numbers with locally
nonvanishing denominator. Only the germ of the function is specified. -/
def RegularOverAlgebraics (z : Vec d → I → ℂ) (f : Vec d → ℂ) : Prop :=
  ∃ p q : MvPolynomial I K, ∀ᶠ t in 𝓝 (0 : Vec d),
    eval₂ ι (z t) q ≠ 0 ∧ f t = eval₂ ι (z t) p / eval₂ ι (z t) q

variable {z : Vec d → I → ℂ} {f g : Vec d → ℂ}

namespace RegularOverAlgebraics

/-- For a chart continuous at the center, check the denominator only there. -/
theorem of_ratio (hz : ContinuousAt z 0) {p q : MvPolynomial I K}
    (hq : eval₂ ι (z 0) q ≠ 0)
    (hf : ∀ᶠ t in 𝓝 (0 : Vec d), f t = eval₂ ι (z t) p / eval₂ ι (z t) q) :
    RegularOverAlgebraics z f := by
  have hc : ContinuousAt (fun t => eval₂ ι (z t) q) 0 := by
    simp only [← eval_map]
    exact (MvPolynomial.map ι q).continuous_eval.continuousAt.comp hz
  exact ⟨p, q, (hc.eventually_ne hq).and hf⟩

theorem of_complex_ratio (hz : ContinuousAt z 0) {p q : MvPolynomial I ℂ}
    (hp : ∀ e, IsAlgebraic ℚ (p.coeff e)) (hq : ∀ e, IsAlgebraic ℚ (q.coeff e))
    (hq₀ : eval (z 0) q ≠ 0)
    (hf : ∀ᶠ t in 𝓝 (0 : Vec d), f t = eval (z t) p / eval (z t) q) :
    RegularOverAlgebraics z f := by
  obtain ⟨P, rfl⟩ := Chow.exists_algebraic_lift hp
  obtain ⟨Q, rfl⟩ := Chow.exists_algebraic_lift hq
  simp only [eval_map] at hq₀ hf
  exact of_ratio hz hq₀ hf

theorem polynomial (p : MvPolynomial I K) :
    RegularOverAlgebraics z (fun t => eval₂ ι (z t) p) := by
  exact ⟨p, 1, Eventually.of_forall fun t => by simp⟩

theorem add (hf : RegularOverAlgebraics z f) (hg : RegularOverAlgebraics z g) :
    RegularOverAlgebraics z (fun t => f t + g t) := by
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨u, v, h'⟩ := hg
  refine ⟨p * v + q * u, q * v, ?_⟩
  filter_upwards [h, h'] with t ht ht'
  simp only [eval₂_add, eval₂_mul, ht.2, ht'.2]
  exact ⟨mul_ne_zero ht.1 ht'.1, div_add_div _ _ ht.1 ht'.1⟩

theorem mul (hf : RegularOverAlgebraics z f) (hg : RegularOverAlgebraics z g) :
    RegularOverAlgebraics z (fun t => f t * g t) := by
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨u, v, h'⟩ := hg
  refine ⟨p * u, q * v, ?_⟩
  filter_upwards [h, h'] with t ht ht'
  simp only [eval₂_mul, ht.2, ht'.2]
  exact ⟨mul_ne_zero ht.1 ht'.1, div_mul_div_comm ..⟩

theorem eval_regular {x : Vec d → J → ℂ}
    (hx : ∀ j, RegularOverAlgebraics z (fun t => x t j)) (p : MvPolynomial J K) :
    RegularOverAlgebraics z (fun t => eval₂ ι (x t) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval₂_C] using polynomial (z := z) (C c)
  | add p q hp hq => simpa only [eval₂_add] using hp.add hq
  | mul_X p j hp => simpa only [eval₂_mul, eval₂_X] using hp.mul (hx j)

/-- Only the numerator needs the genericity assumption. -/
theorem eventually_zero (hf : RegularOverAlgebraics z f)
    (hg : AlgebraicRelationsPersist z) (h₀ : f 0 = 0) :
    ∀ᶠ t in 𝓝 (0 : Vec d), f t = 0 := by
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨hq, he⟩ := h.self_of_nhds
  have hp : eval₂ ι (z 0) p = 0 := by
    rw [h₀, eq_div_iff hq, zero_mul] at he
    exact he.symm
  filter_upwards [h, hg p hp] with t ht ht'
  rw [ht.2, ht', zero_div]

end RegularOverAlgebraics

theorem AlgebraicRelationsPersist.of_regular (hg : AlgebraicRelationsPersist z)
    {x : Vec d → J → ℂ} (hx : ∀ j, RegularOverAlgebraics z (fun t => x t j)) :
    AlgebraicRelationsPersist x :=
  fun p hp => (RegularOverAlgebraics.eval_regular hx p).eventually_zero hg hp

/-- Regular matrix entries in a chart generic for algebraic relations
satisfy the rational relation hypothesis of the marking system. -/
theorem relationsPersist_of_regular (hg : AlgebraicRelationsPersist z)
    {M : Vec d → Matrix J L ℂ}
    (hM : ∀ i j, RegularOverAlgebraics z (fun t => M t i j)) : RelationsPersist M := by
  let x := fun (t : Vec d) (ij : J × L) => M t ij.1 ij.2
  have hx : AlgebraicRelationsPersist x := hg.of_regular (fun ij => hM ij.1 ij.2)
  intro p hp
  have he (t : Vec d) :
      eval₂ ι (x t) (MvPolynomial.map (algebraMap ℚ K) p) =
        eval₂ (algebraMap ℚ ℂ) (x t) p := by
    rw [eval₂_map, ← IsScalarTower.algebraMap_eq ℚ K ℂ]
  exact (hx _ ((he 0).trans hp)).mono fun t ht => (he t).symm.trans ht

/-- In a finite-dimensional chart one neighborhood works for all
algebraic relations of the central tuple. -/
theorem AlgebraicRelationsPersist.simultaneous [Finite I] (hg : AlgebraicRelationsPersist z) :
    ∀ᶠ t in 𝓝 (0 : Vec d), ∀ p : MvPolynomial I K,
      eval₂ ι (z 0) p = 0 → eval₂ ι (z t) p = 0 := by
  classical
  let A := fun t => RingHom.ker (eval₂Hom ι (z t))
  obtain ⟨F, hF⟩ : (A 0).FG := IsNoetherian.noetherian _
  have h (p : F) : ∀ᶠ t in 𝓝 (0 : Vec d), p.val ∈ A t := by
    apply hg
    change p.val ∈ A 0
    rw [← hF]
    exact Ideal.subset_span p.property
  filter_upwards [eventually_all.mpr h] with t ht
  change A 0 ≤ A t
  rw [← hF, Ideal.span_le]
  exact fun p hp => ht ⟨p, hp⟩

end ZilberPink.Coordinates
