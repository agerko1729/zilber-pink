import ZilberPink.ConjugateClosureReturn

/-!
# Integral logarithmic systems without a prescribed weight
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates AffineLine PathCover Infinitesimal ConjugateReturn Set
open scoped Matrix.Norms.Frobenius
noncomputable section

structure IntegralSystem {P : Finset ℂ} (x : punctured P) (r : ℕ) where
  A : ℂ → Mat r
  L : Mat r
  det : L.det ≠ 0
  analytic : AnalyticOnNhd ℂ A (punctured P)
  acted : ∀ σ : ArithmeticAut, AnalyticOnNhd ℂ (conjugate σ A) (punctured P)
  ends : LogarithmicEnds P A
  integral : ∀ γ : Path x x, ∀ i j, ∃ n : ℤ, (n:ℂ) = returnMatrix A γ L i j

namespace IntegralSystem

variable {P : Finset ℂ} {x : punctured P} {r : ℕ} (S : IntegralSystem x r)
local notation "G" => FundamentalGroup (punctured P) x

def betti : G →* Mat r := returnRep S.analytic x S.det

theorem map_det (σ : ArithmeticAut) : (σ.toRingHom.mapMatrix S.L).det ≠ 0 := by
  rw [← RingHom.map_det,map_ne_zero]
  exact S.det

def actedRep (σ : ArithmeticAut) : G →* Mat r := returnRep (S.acted σ) x (S.map_det σ)

theorem integral_entry (g : G) (i j : Fin r) : ∃ n : ℤ, (n:ℂ) = S.betti g i j := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  rw [betti,returnRep_loop]
  exact S.integral γ i j

def change (g : G) : RationalChange r where
  l := S.betti g
  v := S.betti g⁻¹
  lv := by rw [← map_mul,mul_inv_cancel,map_one]
  vl := by rw [← map_mul,inv_mul_cancel,map_one]
  l_rat i j := by obtain ⟨n,hn⟩ := S.integral_entry g i j;exact ⟨n,by simpa using hn⟩
  v_rat i j := by obtain ⟨n,hn⟩ := S.integral_entry g⁻¹ i j;exact ⟨n,by simpa using hn⟩

theorem rational : RationalGroup (frameClosure (range S.betti)) := by
  apply RegularHom.rational_closure
  · exact ⟨1,map_one _⟩
  · rintro _ ⟨g,rfl⟩ _ ⟨u,rfl⟩
    exact ⟨g*u,map_mul _ _ _⟩
  rintro σ _ ⟨g,rfl⟩
  refine ⟨g,Matrix.ext fun i j => ?_⟩
  obtain ⟨n,hn⟩ := S.integral_entry g i j
  change S.betti g i j = σ (S.betti g i j)
  rw [← hn,map_intCast]

theorem mem_closure (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val)
    (σ : ArithmeticAut) (g : G) : S.actedRep σ g ∈ frameClosure (range S.betti) := by
  obtain ⟨D⟩ := Tensor.exists_lineDetector S.rational
  apply D.mem_of_squareAction
  · exact Matrix.det_ne_zero_of_right_inverse (show S.actedRep σ g * S.actedRep σ g⁻¹ = 1 by
      rw [← map_mul,mul_inv_cancel,map_one])
  have hh (δ : Path x x) : (D.squareAction.F (returnMatrix S.A δ S.L)).mulVec D.squareVector = D.squareVector := by
    rw [← returnRep_loop S.analytic x S.det δ]
    let h : G := .fromPath (.mk δ)
    exact D.squareAction_fixed (e:=S.change h) ⟨S.integral_entry h,S.integral_entry h⁻¹⟩
      ⟨(S.change h).det_left_ne_zero,MatrixWords.subset_affine _ (mem_range_self h)⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  rw [actedRep,returnRep_loop]
  have he := D.squareAction.preserves hp hx S.det S.analytic S.ends σ (S.acted σ) D.squareVector hh γ
  rwa [D.squareVector_map] at he

variable (x) {A : ℂ → Mat r} {V : Variation (model P) r}
    (C : Realization V A) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A)

def ofRealization : IntegralSystem x r where
  A := A
  L := initial x C
  det := initial_det x C
  analytic _ h := C.analytic_connection h
  acted := conjugate_analytic hp C ha
  ends := ha
  integral γ i j := by
    rw [initial,C.returnMatrix_eq_betti γ]
    obtain ⟨B,hB⟩ := V.loopMatrices_integral (classicalLine P) x (.fromPath (.mk γ))
    exact ⟨_,congrArg (fun X : Mat r => X i j) hB⟩

theorem betti_eq : (ofRealization x C hp ha).betti = V.loopMatrices (classicalLine P) x := by
  apply MonoidHom.ext
  intro g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  rw [betti,returnRep_loop]
  exact C.returnMatrix_eq_betti γ

end IntegralSystem
end
end ZilberPink.Fuchsian
