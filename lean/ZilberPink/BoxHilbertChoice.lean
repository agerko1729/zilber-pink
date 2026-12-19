import ZilberPink.BoxHilbertScale
import ZilberPink.BoxHilbertFiber

/-!
# A totally bounded parameter avoiding the exceptional locus
-/

namespace ZilberPink.BoxHilbert

open Polynomial
noncomputable section

open Coordinates
open Separation (CoeffField)
variable {n q : ℕ} {E : CoeffField}

def region (p : Poly E n) : Set (Vec n) :=
  Metric.ball 0 3 ∩ {z | MvPolynomial.eval₂ (algebraMap E ℂ) z p ≠ 0}

theorem region_open (p : Poly E n) : IsOpen (region p) := by
  simp only [region,← MvPolynomial.eval_map]
  exact Metric.isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)

theorem region_nonempty {p : Poly E n} (h : p ≠ 0) : (region p).Nonempty := by
  have hn : MvPolynomial.map (algebraMap E ℂ) p ≠ 0 := fun hp =>
    h (MvPolynomial.map_injective _ (algebraMap E ℂ).injective (hp.trans (map_zero _).symm))
  obtain ⟨v,hv,hw⟩ := ((PrimeChart.frequently_eval_ne hn 0).and_eventually
    (Metric.ball_mem_nhds _ (show (0:ℝ)<3 by norm_num))).exists
  exact ⟨v,hw,by rwa [MvPolynomial.eval_map] at hv⟩

variable {R : Type} [CommRing R] (ρ : Poly E n →+* R) (D : ℕ) (x : Fin q → R) (p : Poly E n)

structure Choice where
  field : CoeffField
  number : NumberField field
  contain : E ≤ field
  φ : Poly E n →+* field
  fixes : ∀ a, (φ (MvPolynomial.C a):ℂ) = (a:E)
  small : ∀ j, Small (φ (MvPolynomial.X j))
  avoids : φ p ≠ 0
  fiber : GoodFiber ρ D x φ

attribute [instance] Choice.number

theorem exists_choice [NumberField E] (hp : p ≠ 0) (h : ∀ z, Nonempty (Equation ρ D z)) :
    Nonempty (Choice ρ D x p) := by
  classical
  obtain ⟨s,hs⟩ := fiber_tests ρ D x h
  obtain ⟨F,hF,φ,he,hb,hφ⟩ := solve n (insert p s.1,s.2)
  have hc : E ≤ F := by
    intro y hy
    let t := φ (MvPolynomial.C (⟨y,hy⟩:E))
    have ht : (t:ℂ) = y := he ⟨y,hy⟩
    exact ht ▸ t.2
  have h' : Solves s φ := ⟨fun _ hx => hφ.nonzero _ (Finset.mem_insert_of_mem hx),hφ.irreducible⟩
  exact ⟨⟨F,hF,hc,φ,he,hb,hφ.nonzero p (Finset.mem_insert_self ..) hp,hs F φ h'⟩⟩

namespace Choice
variable {ρ D x p} (C : Choice ρ D x p)

def val : Vec n := fun j => C.φ (MvPolynomial.X j)

theorem eval (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) (g : Poly E n) :
    σ (C.φ g:ℂ) = MvPolynomial.eval₂ (algebraMap E ℂ) (σ ∘ C.val) g := by
  let a := σ.toRingHom.comp ((algebraMap C.field ℂ).comp C.φ)
  have h : a = MvPolynomial.eval₂Hom (algebraMap E ℂ) (σ ∘ C.val) := by
    apply MvPolynomial.ringHom_ext
    · intro y
      rw [MvPolynomial.eval₂Hom_C]
      exact (congrArg σ (C.fixes y)).trans (hσ y)
    · intro j
      rw [MvPolynomial.eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h g

theorem mem (σ : ℂ ≃+* ℂ) (hσ : ∀ a : E, σ (a:ℂ) = a) : σ ∘ C.val ∈ region p := by
  constructor
  · rw [Metric.mem_ball,dist_zero_right]
    exact ((pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr (fun j => (C.small j).bound σ)).trans_lt (by norm_num)
  change MvPolynomial.eval₂ (algebraMap E ℂ) _ _ ≠ 0
  rw [← C.eval σ hσ]
  exact (_root_.map_ne_zero σ).mpr ((_root_.map_ne_zero (algebraMap C.field ℂ)).mpr C.avoids)

end Choice
end
end ZilberPink.BoxHilbert
