import ZilberPink.DominantGraphMaps

/-!
# Conjugating dominant regular maps between arithmetic bases
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace DominantMap

variable {A B : ModelObj} (F : DominantMap A B)

variable (hA : A.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics) (σ : ArithmeticAut)

def changeField := hB.act σ ∘ F.f ∘ (hA.act σ).symm

theorem changeField_apply (x : A.X) : F.changeField hA hB σ (hA.act σ x) = hB.act σ (F.f x) := by
  simp [changeField]

theorem changeField_regular : A.M.RegularInCharts B.M (F.changeField hA hB σ) := by
  intro y
  obtain ⟨x,rfl⟩ := (hA.act σ).surjective y
  obtain ⟨U,i,j,P,D,ho,hx,he⟩ := F.regular x
  let m : PrimeChart.Pol A.n →+* PrimeChart.Pol A.n := MvPolynomial.map σ.toRingHom
  refine ⟨hA.act σ '' U,i,j,m ∘ P,m ∘ D,(hA.act σ).isOpenMap _ ho,⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨hi,hj,h⟩ := he u hu
  rw [F.changeField_apply]
  obtain ⟨hi',heA⟩ := hA.chart_act σ hi
  obtain ⟨hj',heB⟩ := hB.chart_act σ hj
  refine ⟨hi',hj',fun k => ?_⟩
  have hm (p : PrimeChart.Pol A.n) : MvPolynomial.eval (A.M.chart i (hA.act σ u)) (m p) =
      σ (MvPolynomial.eval (A.M.chart i u) p) := by
    rw [heA]
    change MvPolynomial.eval (σ.toRingHom ∘ A.M.chart i u) (MvPolynomial.map σ.toRingHom p) = _
    rw [← MvPolynomial.map_eval]
    rfl
  simp only [Function.comp_apply,hm,heB,(h k).2,map_div₀]
  exact ⟨(map_ne_zero σ).mpr (h k).1,True.intro⟩

def conjugate : DominantMap A B := ⟨F.changeField hA hB σ,F.changeField_regular hA hB σ,
  (hB.act σ).surjective.denseRange.comp (F.dense.comp (hA.act σ).symm.surjective.denseRange F.regular.continuous)
    (hB.act σ).continuous⟩

end DominantMap
end
end ZilberPink.Coordinates
