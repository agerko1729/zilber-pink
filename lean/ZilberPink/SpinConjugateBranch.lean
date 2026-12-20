import ZilberPink.SpinConjugatePair
import ZilberPink.SpinConjugateSimple
import ZilberPink.LegendreGraphConjugacy

/-! Algebraic plane branches of the moving projective correspondence persist under arithmetic conjugation. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open OrbitDescent.Jet ConjugateReturn
variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2}

theorem Branch.conjugate (h : Branch P Q A B) (σ : ArithmeticAut) (hA : Regular P A) (hB : Regular Q B) :
    Nonempty (Branch (P.image σ) (Q.image σ) (conjugate σ A) (conjugate σ B)) := by
  obtain ⟨J,hd⟩ := h.exists_simple
  obtain ⟨f,hf,h₀,hC⟩ := Legendre.PlaneGraph.exists_conjugate σ J.hf J.eqn hd
  have hD : RationalPair σ.toRingEquiv (Legendre.PlaneGraph.point J.x J.f)
      (Legendre.PlaneGraph.point (σ J.x) f) J.f f := RationalPair.coord 1
  obtain ⟨G,hG,hg,hg'⟩ := EllipticMotion.exists_conjugate hA J.hx J.linearG J.detG σ
  obtain ⟨H,hH,hh,hh'⟩ := EllipticMotion.exists_conjugate hB J.hy J.linearH J.detH σ
  have he (i j : Fin 2) : GermPair σ (fun t => J.H (J.f t) i j) (fun t => H (f t) i j) := by
    have hv := (hD.germPair hC).sub (GermPair.const σ (J.f 0))
    have hw := (hh' i j).compose hv (sub_self _) (by rw [h₀,sub_self])
    simpa only [comp_def,add_sub_cancel] using hw
  obtain ⟨hden,hr,hm⟩ := paired_conic (G:=fun t => J.G (J.x+t)) (G':=fun t => G (σ J.x+t))
    (H:=fun t => J.H (J.f t)) (H':=fun t => H (f t)) hg' he J.detH J.denom J.relation J.moving
  let p := J.p.map σ.toRingHom
  have hp : p ≠ 0 := fun hu => J.hp (MvPolynomial.map_injective _ σ.injective (hu.trans (map_zero _).symm))
  have hq : ∀ᶠ t in 𝓝 0, MvPolynomial.eval ![σ J.x+t,f t] p = 0 :=
    ((RationalPair.polynomial σ.toRingEquiv _ _ J.p).germPair hC).zero_iff.mp J.eqn
  have hx : σ J.x ∉ P.image σ := by simpa only [Finset.mem_image,σ.injective.eq_iff,exists_eq_right] using J.hx
  have hy : f 0 ∉ Q.image σ := by simpa only [h₀,Finset.mem_image,σ.injective.eq_iff,exists_eq_right] using J.hy
  exact ⟨⟨σ J.x,J.j,G,H,f,p,hx,hy,hf,hp,hq,hG,h₀.symm ▸ hH,hg,h₀.symm ▸ hh,hr,hden,hm⟩⟩

end
end ZilberPink.Fuchsian.SpinSquare
