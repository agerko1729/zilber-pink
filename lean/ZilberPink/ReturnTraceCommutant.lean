import ZilberPink.ReturnTraceAction
import ZilberPink.ConjugateReturnOne
import ZilberPink.ZKLoop

/-!
# The commutant after conjugating a logarithmic connection

Global horizontal endomorphisms are regular. Conjugating
their coefficients transfers the commutant to the scalar
conjugate at the corresponding initial frame.
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Filter Coordinates FilteredLine AffineLine PathCover Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (x : punctured P) (C : Realization V A) (σ : ArithmeticAut)

local notation "ρ" => V.loopMatrices (classicalLine P) x
local notation "G" => FundamentalGroup (punctured P) x

def initial := C.C (of x.val x.property) x.val

theorem initial_det : (initial x C).det ≠ 0 := C.det (of x.val x.property)

theorem initial_map_det : (σ.toRingHom.mapMatrix (initial x C)).det ≠ 0 := by
  rw [← RingHom.map_det,map_ne_zero]
  exact initial_det x C

theorem map_betti (g : G) : σ.toRingHom.mapMatrix (ρ g) = ρ g := by
  obtain ⟨J,hJ⟩ := V.loopMatrices_integral (classicalLine P) x g
  rw [← hJ]
  exact Matrix.ext fun i j => map_intCast σ (J i j)

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A)

def conjugateRep : G →* Mat r :=
  returnRep (conjugate_analytic hp C ha σ) x (initial_map_det x C σ)

theorem commutant (hx : IsAlgebraic ℚ x.val) (T : Mat r) (h : ∀ g, ρ g * T = T * ρ g) :
    ∀ g, conjugateRep x C σ hp ha g * T = T * conjugateRep x C σ hp ha g := by
  let hA : AnalyticOnNhd ℂ A (punctured P) := fun _ ht => C.analytic_connection ht
  let hB := conjugate_analytic hp C ha σ
  let M := initial x C
  let N := σ.toRingHom.mapMatrix M
  let U := σ.symm.toRingHom.mapMatrix T
  have hu : σ.toRingHom.mapMatrix U = T := Matrix.ext fun i j => σ.apply_symm_apply (T i j)
  have hs : Generates (Set.univ : Set (Path x x)) := by
    obtain ⟨S,_,hs⟩ := exists_generating_loops P x
    exact top_unique (hs.ge.trans (Submonoid.closure_mono (Set.image_mono (Set.subset_univ _))))
  have he (γ : Path x x) : returnMatrix A γ M * U = U * returnMatrix A γ M := by
    rw [show returnMatrix A γ M = _ from C.returnMatrix_eq_betti γ]
    have ht := congrArg σ.symm.toRingHom.mapMatrix (h (.fromPath (.mk γ)))
    simpa only [map_mul,map_betti x σ.symm] using ht
  obtain ⟨F,hF,h₀⟩ := (hs.intertwines_iff_horizontal hA hA (initial_det x C) (initial_det x C) U).mp (fun γ _ => he γ)
  have hr := hF.regular_of_logarithmicEnds ha ha
  have hi : σ.toRingHom.mapMatrix M⁻¹ = N⁻¹ := EndHodge.map_inv σ.toRingHom (initial_det x C)
  have hv : conjugate σ F x.val = N * T * N⁻¹ := by
    rw [conjugate,ArithmeticAut.fix σ.symm hx,h₀,map_mul,map_mul,hu,hi]
  have hk := (hs.intertwines_iff_horizontal hB hB (initial_map_det x C σ) (initial_map_det x C σ) T).mpr
    ⟨_,hF.conjugated hr hp σ,hv⟩
  intro g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  rw [conjugateRep,returnRep_loop]
  exact hk γ (Set.mem_univ _)

end
end ZilberPink.Fuchsian.ConjugateReturn
