import ZilberPink.MixedWordsOrdinary
import ZilberPink.AdjointMeridianBlocks

/-!
# All substituted dyadic traces from two values on the commutator
-/

namespace ZilberPink.Fuchsian.MixedWords

open Set Coordinates AffineLine Trace Arithmetic RiemannCover.Inertia
noncomputable section

local notation "P" => Fricke.points
variable {r : ℕ} {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val)
  (W : Variation (model P) r)

def Generators.betti (L : Generators (planePoint x)) : (model P).Loops x :=
  (MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)).symm L.word

def substituted (t : (model P).Loops x) (g : RiemannCover.galoisGroup (planePoint x)) : ℚ_[2] :=
  matrixTrace (W.dyadicPi x) (galoisAction algebraic_zero_one hx g (eta _ t))

theorem substituted_continuous (t : (model P).Loops x) : Continuous (substituted hx W t) :=
  (W.continuous_matrixTrace x).comp (galoisAction_continuous algebraic_zero_one hx _)

theorem substituted_one (f : ℚ_[2] →+* ℂ) (t : (model P).Loops x) :
    IsAlgebraic ℚ (f (substituted hx W t 1)) := by
  unfold substituted matrixTrace
  rw [map_one]
  change IsAlgebraic ℚ (f (W.dyadicPi x (eta _ t)).trace)
  rw [AddMonoidHom.map_trace,W.map_dyadicPi_eta,← planeLoops_matrix]
  exact FrickeSpin.ordinary_algebraic _ _

variable {V : Variation (model P) r} (D : V.MonodromySplit (smooth P) x)
  (L : Generators (planePoint x)) (f : ℚ_[2] →+* ℂ)

theorem dyadic_algebraic (hr : D.s = 6) (g : RiemannCover.galoisGroup (planePoint x))
    (h₁ : IsAlgebraic ℚ (f (substituted hx D.moving.variation L.betti g)))
    (h₂ : IsAlgebraic ℚ (f (substituted hx D.moving.variation (L.betti*L.betti) g)))
    (t : (model P).Loops x) : IsAlgebraic ℚ (f (substituted hx D.moving.variation t g)) := by
  let W := D.moving.variation
  let e := MulEquiv.ofBijective (planeLoops x) (planeLoops_bijective x)
  let l := (eta _).comp e.symm.toMonoidHom
  let σ := galoisAction algebraic_zero_one hx g
  let ρ := f.mapMatrix.toMonoidHom.comp ((W.dyadicPi x).comp (σ.toMonoidHom.comp l))
  have hρ (u) : ρ u ∈ D.E.bracketGroup :=
    GroupRigidity.monodromy_preserves_bracket D x (W.dyadicPi_mem_complex f (σ (l u)))
  have hm (q : Place) (hq : q.conjugate (RiemannCover.extension g).val = q)
      {u : FundamentalGroup (PathCover.punctured P) (planePoint x)} (hu : Meridian q u) :
      Spectral (ρ u) := by
    have he : Meridian q (planeLoops x (e.symm u)) := by
      change Meridian q (e (e.symm u))
      rwa [e.apply_symm_apply]
    exact fun _ ht => GroupRigidity.algebraic_spectrum_meridian W f algebraic_zero_one hx g he (hq.symm ▸ he) ht
  have he (u) : (ρ u).trace = f (substituted hx W (e.symm u) g) := by
    change ((W.dyadicPi x (σ (eta _ (e.symm u)))).map f).trace = f (W.dyadicPi x (σ (eta _ (e.symm u)))).trace
    rw [AddMonoidHom.map_trace]
  have hk : Known ρ L.word := by
    unfold Known
    rw [he,he,map_mul]
    exact ⟨h₁,h₂⟩
  obtain ⟨F⟩ := bracket_frames D hr
  have hh := (F.action ρ hρ).algebraic L.generates
    (hm (some 1) (by simp [Place.conjugate]) L.one)
    (hm (some 0) (by simp [Place.conjugate]) L.zero) (hm none rfl L.both) hk (e t)
  rwa [he,e.symm_apply_apply] at hh

end
end ZilberPink.Fuchsian.MixedWords
