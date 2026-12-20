import ZilberPink.MotionReturnTest

/-!
# A connected arithmetic model of a coefficient tuple with distinct marked punctures
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

open TubeModel

structure SpectrumModel (p : Vec n) (π : Fin l → Fin n) (w : ℂ) where
  T : ModelObj
  hT : T.M.StableOverAlgebraics
  j : Fin T.n
  i : Fin n → Fin T.n
  hj : ∀ t, T.M.rep t j ≠ 0
  b : T.X
  center : T.M.chart j b ∘ i = p
  generic : T.M.arithmeticClosure {b} = univ
  good : ∀ t, t ∈ admissible (T:=T) (j:=j) (i ∘ π) w

theorem exists_spectrumModel {p : Vec n} {π : Fin l → Fin n} (hw : IsAlgebraic ℚ w)
    (hi : Injective (p ∘ π)) (hn : w ∉ Finset.univ.image (p ∘ π)) : Nonempty (SpectrumModel p π w) := by
  obtain ⟨A,ha,j,i,x,hj,he,_,_⟩ := exists_affine_tuple p
  have hs : x ∈ admissible (j:=j) (i ∘ π) w := by
    change Injective ((A.M.chart j x ∘ i) ∘ π) ∧ ∀ t, ((A.M.chart j x ∘ i) ∘ π) t ≠ w
    rw [he]
    exact ⟨hi,fun t h => hn (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,h⟩)⟩
  obtain ⟨L,b,hb,hg,hu⟩ := exists_envelope_open ha x (admissible_open ha hj (i ∘ π) w)
    (admissible_invariant ha hj (i ∘ π) w hw) hs
  refine ⟨L.obj,L.stable,j,i,fun t => hj (L.val t),b,?_,hg,fun t => hu t.property.1⟩
  change A.M.chart j (L.val b) ∘ i = p
  rw [hb,he]

namespace SpectrumModel
variable {p : Vec n} {π : Fin l → Fin n} (M : SpectrumModel p π w)

def tuple (x : M.T.M.Points) := M.T.M.chart M.j (M.T.M.value x) ∘ M.i

theorem tuple_at : M.tuple (M.T.M.point M.b) = p := M.center

theorem tuple_act (σ : ArithmeticAut) : M.tuple (M.T.M.point (M.hT.act σ M.b)) = σ ∘ p := by
  change M.T.M.chart M.j (M.hT.act σ M.b) ∘ M.i = _
  rw [(M.hT.chart_act σ (M.hj M.b)).2,Function.comp_assoc,M.center]

theorem continuous_tuple : Continuous M.tuple := by
  have h : Continuous (M.T.M.chart M.j ∘ M.T.M.value) :=
    continuous_iff_continuousAt.mpr fun z => M.T.M.continuousAt_chart (M.hj _)
  exact continuous_pi fun i => (continuous_apply (M.i i)).comp h

theorem specializes (t : M.T.M.Points) : Specialization.Specializes p (M.tuple t) := by
  have he := (M.T.M.mem_arithmeticClosure_iff_chart (M.hj M.b) (M.hj (M.T.M.value t))).mp
    (by rw [M.generic];exact mem_univ _)
  have hh := specializes_proj M.i he
  rwa [M.center] at hh

end SpectrumModel

end
end ZilberPink.ScottMotion
