import ZilberPink.SpinFieldGerm
import ZilberPink.PeriodSquareArithmetic

/-!
# The field of definition of the curve of a rationally matched ternary germ
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P Q : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model Q) 3}
    {i : Space P} {k : Space Q} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

open Infinitesimal
variable {δ : ArithmeticDerivation} {B B' : ℂ → Mat 3}

open Plane

theorem dim_pair : sdim (whole (Pair P Q)) = 2 := by
  rw [←(model P).productVariety_whole (model Q),(model P).sdim_productVariety,sdim_whole,sdim_whole]
  rfl

theorem small_pair {Z : Subvariety (Pair P Q)} (hZ : Z ≠ whole (Pair P Q)) : sdim Z ≤ 1 := by
  have he := sdim_strictMono ((M P Q).height_lt_top (whole _)) (lt_of_le_of_ne (le_whole _) hZ)
  rw [dim_pair] at he
  omega

theorem pair_point {z : Pair P Q} (hu : IsAlgebraic ℚ (coord z.fst)) (hv : IsAlgebraic ℚ (coord z.snd)) :
    (M P Q).AlgebraicPoint z := by
  have h (L : Finset ℂ) (a : Space L) (ha : IsAlgebraic ℚ (coord a)) (b : Fin 2) :
      IsAlgebraic ℚ ((model L).rep a b) := by
    fin_cases b
    · exact isAlgebraic_one
    exact ha
  refine ⟨1,one_ne_zero,fun b => ?_⟩
  rw [one_mul]
  exact (h _ _ hu _).mul (h _ _ hv _)

theorem algebraic_avoids {S : Set ℂ} (h : S ∈ 𝓝 x) {F : Set ℂ} (hf : F.Finite) :
    ∃ t ∈ S, t ∉ F ∧ IsAlgebraic ℚ t := by
  obtain ⟨u,hu,hn⟩ := (infinite_of_mem_nhds x (interior_mem_nhds.mpr h)).exists_notMem_finite hf
  have ht : Tendsto (fun v : Fin 1 → ℂ => v 0) (𝓝 (fun _ => u)) (𝓝 u) := (continuous_apply _).tendsto _
  have he := ht.eventually ((isOpen_interior.eventually_mem hu).and (hf.isClosed.isOpen_compl.eventually_mem hn))
  obtain ⟨v,⟨hv,hv'⟩,ha,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense (fun _ : Fin 1 => u)) _ he
  exact ⟨v 0,interior_subset hv,hv',ha 0⟩

theorem curve_defined (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hQ : ∀ t ∈ Q, IsAlgebraic ℚ t)
    {Z : Subvariety (Pair P Q)} (hZ : Z ≠ whole _) {g : ℂ → ℂ}
    (h : ∀ᶠ t in 𝓝 x, t ∉ P ∧ g t ∉ Q ∧ path P Q g t ∈ (Z : Set (Pair P Q)) ∧
      (IsAlgebraic ℚ t → IsAlgebraic ℚ (g t))) : Chow.DefinedOverAlgebraics (M P Q).chow Z := by
  let S := {z ∈ (Z : Set (Pair P Q)) | (M P Q).AlgebraicPoint z}
  have hs : S.Infinite := by
    intro hf
    obtain ⟨t,⟨hu,hv,hw,hh⟩,hn,ht⟩ := algebraic_avoids h (hf.image (fun z => coord z.fst))
    have ha : (M P Q).AlgebraicPoint (path P Q g t) :=
      pair_point (by simpa only [path,coord_line hu] using ht) (by simpa only [path,coord_line hv] using hh ht)
    exact hn ⟨_,⟨hw,ha⟩,coord_line hu⟩
  have hh : closure S ⊆ Z := closure_minimal (fun _ h => h.1) Z.isClosed
  have he : closure S = Z := by
    refine subset_antisymm hh ?_
    by_contra hn
    exact hs (((M P Q).finite_proper_curve (small_pair hZ) isClosed_closure hh hn).subset subset_closure)
  rw [←he]
  exact ((model P).stableOverAlgebraics_segre (model Q) (stable_of_algebraic hP)
    (stable_of_algebraic hQ)).closure_defined_of_algebraicPoint (fun _ h => h.2)

end
end ZilberPink.Fuchsian.SpinSquare.PointField
