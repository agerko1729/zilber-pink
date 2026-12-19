import ZilberPink.AANTransport

/-!
# Flat Lie descent on the whole path groupoid
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)


open Arithmetic

theorem complexTransport_bracket :
    D.moving.variation.complexTransport.Bracket (fun _ => D.E.br ℂ) := by
  intro x y p u v
  obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact D.transport_preserves_bracket (x := M.value x) (y := M.value y) γ u v

variable (Q : ComplexTransport M.Points (Vec D.s)) (b : M.Points → Vec D.s → Vec D.s → Vec D.s)

def LieIso (f : M.Points → Vec D.s ≃ₗ[ℂ] Vec D.s) : Prop :=
  D.moving.variation.complexTransport.Flat Q f ∧
    ∀ x u v, f x (D.E.br ℂ u v) = b x (f x u) (f x v)

theorem LieIso.unique {f g : M.Points → Vec D.s ≃ₗ[ℂ] Vec D.s}
    (hf : D.LieIso Q b f) (hg : D.LieIso Q b g) : f = g := by
  letI := M.pathConnected_points
  have he : f (M.point z) = g (M.point z) := by
    apply D.unique_lie_comparison (b (M.point z)) (hf.2 _) (hg.2 _) (D.moving.variation.index_loopChange z ⊤)
    rintro _ ⟨k,_,rfl⟩
    refine ⟨Q.along k.toPath, ?_, ?_⟩
    · have h := hf.1 k.toPath
      rw [complexTransport_loop] at h
      exact fun v => DFunLike.congr_fun h v
    have h := hg.1 k.toPath
    rw [complexTransport_loop] at h
    exact fun v => DFunLike.congr_fun h v
  funext x
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (M.point z) x)
  exact mul_right_cancel ((hf.1 γ).trans (by rw [he,← hg.1 γ]))

theorem exists_lieIso (hb : Q.Bracket b)
    (L : Subgroup (FundamentalGroup M.Points (M.point z))) [L.FiniteIndex]
    (u : Vec D.s ≃ₗ[ℂ] Vec D.s) (hu : ∀ x y, u (D.E.br ℂ x y) = b (M.point z) (u x) (u y))
    (he : ∀ g ∈ L, ∀ v, u ((D.moving.variation.loopChange z g).l.mulVec v) = Q.along g.toPath (u v)) :
    ∃ f, D.LieIso Q b f ∧ f (M.point z) = u := by
  letI := M.pathConnected_points
  let W := D.moving.variation
  have ht := D.descend_loop_equivariance L (Q.loopEquiv (M.point z)) (b (M.point z))
    (fun g => hb g.toPath) u hu he
  have hh (g : FundamentalGroup M.Points (M.point z)) (v : Vec D.s) :
      u (W.complexTransport.monodromy (M.point z) g v) = Q.monodromy (M.point z) g (u v) := by
    change u (W.complexTransport.along g.toPath v) = _
    rw [complexTransport_loop]
    exact ht g v
  obtain ⟨f,⟨hf,hflat⟩,_⟩ := W.complexTransport.existsUnique_flat Q (M.point z) u hh
  refine ⟨f,⟨hflat,?_⟩,hf⟩
  exact hflat.bracket (M.point z) D.complexTransport_bracket hb (by rw [hf]; exact hu)

end ZilberPink.Coordinates.Variation.MonodromySplit
