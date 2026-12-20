import ZilberPink.SpinFieldCurve
import ZilberPink.PGAmbientGraph

/-!
# A transcendental point on the diagonal forces an arithmetic curve to lie in the diagonal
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

theorem diagonal_of_transcendental (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
    {Z : Subvariety (Pair P P)} (hZ : Z ≠ whole _) (h : Chow.DefinedOverAlgebraics (M P P).chow Z)
    (hi : (⟨i,i⟩ : Pair P P) ∈ (Z : Set (Pair P P))) (hx : ¬ IsAlgebraic ℚ (coord i)) :
    ∀ z ∈ (Z : Set (Pair P P)), z.fst = z.snd := by
  let L := model P
  let S := (Z : Set (Pair P P)) ∩ {u | u.fst = u.snd}
  have hc : IsClosed S := Z.isClosed.inter L.isClosed_segre_diagonal
  have hs : (Z : Set (Pair P P)) ⊆ S := by
    by_contra hn
    have hf := (M P P).finite_proper_curve (small_pair hZ) hc inter_subset_left hn
    apply hx
    apply algebraic_of_finite_orbit
    refine (hf.image (fun u => coord u.fst)).subset ?_
    rintro _ ⟨σ,rfl⟩
    let hA := stable_of_algebraic hP
    let hB := L.stableOverAlgebraics_segre L hA hA
    have hm := (hB.image_eq_of_definedOverAlgebraics h σ).subset (mem_image_of_mem _ hi)
    rw [L.act_segre L hA hA] at hm
    refine ⟨⟨hA.act σ i,hA.act σ i⟩,⟨hm,rfl⟩,?_⟩
    simpa using congrFun (hA.chart_act σ (x:=i) (j:=0) (by simp)).2 1
  exact fun _ ht => (hs ht).2

theorem algebraic_curve (h : Good C j) (h' : Good C' l)
    (hx : ∀ᶠ t in 𝓝 x, Active C i j t) (hy : ∀ᶠ t in 𝓝 y, Active C' k l t)
    (hR : Cross.Similarity (V.Q i) (W.Q k) R) (he : Cross.Match (ray C j i) (ray C' l k) R.l x y) :
    ∃ Z ∈ (Cross.paired V W h.weight h'.weight).data.special, Z ≠ whole _ ∧
      Chow.DefinedOverAlgebraics (M P Q).chow Z ∧
      ∃ g : ℂ → ℂ, g x = y ∧ AnalyticAt ℂ g x ∧ ∀ᶠ t in 𝓝 x,
        t ∉ P ∧ g t ∉ Q ∧ path P Q g t ∈ (Z : Set (Pair P Q)) ∧ Cross.Match (ray C j i) (ray C' l k) R.l t (g t) := by
  obtain ⟨Z,hZ,hn,g,hg,ha,hh⟩ := matching_curve h h' hx hy hR he
  have hk := curve_defined h.sites h'.sites hn (hh.mono fun _ ht => ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.2⟩)
  exact ⟨Z,hZ,hn,hk,g,hg,ha,hh.mono fun _ ht => ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1⟩⟩

end
end ZilberPink.Fuchsian.SpinSquare.PointField
