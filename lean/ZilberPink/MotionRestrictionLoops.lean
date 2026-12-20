import ZilberPink.MotionNormalizedSpectrum
import ZilberPink.AACSmooth
import ZilberPink.BelyiInclusion

/-!
# Ordinary loops avoiding finitely many extra points
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {Q P : Finset ℂ} {x y : punctured P}
    {V : Variation (model P) r} {A B : ℂ → Mat r}

open Energy.Characters LogDegree

namespace Restriction

def inc (h : P ⊆ Q) : C(punctured Q,punctured P) :=
  ⟨fun t => ⟨t.val,fun ht => t.property (h ht)⟩,continuous_subtype_val.subtype_mk _⟩

theorem loops (h : P ⊆ Q) (u : punctured Q) (γ : Path (inc h u) (inc h u)) :
    ∃ δ : Path u u, (δ.map (inc h).continuous).Homotopic γ := by
  let M := model P
  let U := {z : AffineLine.Space P | coord z ∉ Q}
  have ho : IsOpen U := by
    letI := M.t1
    exact (Q.finite_toSet.preimage (coord_injective (F:=P)).injOn).isClosed.isOpen_compl
  let E := classicalLine P
  let z : M.value ⁻¹' U := ⟨E (inc h u),u.property⟩
  let η := γ.map E.continuous
  obtain ⟨v,hv⟩ := M.open_fundamental_surjective ho (smooth P) z (.fromPath (.mk η))
  obtain ⟨β,hβ⟩ := Path.Homotopic.Quotient.mk_surjective v.toPath
  change FundamentalGroup.fromPath (.mk β) = v at hβ
  subst v
  change Path.Homotopic.Quotient.mk (β.map continuous_subtype_val) = .mk η at hv
  let f : C(↥(M.value ⁻¹' U),punctured Q) :=
    ⟨fun t => ⟨(E.symm t.val).val,t.property⟩,
      (continuous_subtype_val.comp (E.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  let δ : Path u u := β.map f.continuous
  exact ⟨δ,(Path.Homotopic.Quotient.eq.mp hv).map ⟨E.symm,E.symm.continuous⟩⟩

theorem returns (h : P ⊆ Q) {u : punctured Q} (γ : Path u u) (N : Mat r) :
    returnMatrix A (γ.map (inc h).continuous) N = returnMatrix A γ N :=
  congrFun (framedReturn_eq_of_path (γ:=γ.map (inc h).continuous) (η:=γ)
    (fun _ => rfl) (fun t : ℂ × ℂ => A t.2) (fun _ => N)) 0

theorem spectrum (h : P ⊆ Q) (ha : AnalyticOnNhd ℂ A (punctured P)) (u : punctured Q) :
    spectrumAt Q u.val A = spectrumAt P (inc h u).val A := by
  apply Subset.antisymm
  · rintro _ ⟨z,γ,hz,rfl⟩
    exact ⟨inc h z,γ.map (inc h).continuous,hz,congrArg trace (returns h γ 1)⟩
  rintro _ ⟨z,γ,hz,rfl⟩
  have he : z = inc h u := Subtype.ext hz
  subst z
  obtain ⟨δ,hd⟩ := loops h u γ
  exact ⟨u,δ,rfl,by rw [←returns h,returnMatrix_homotopic ha hd]⟩

end Restriction
end
end ZilberPink.ScottMotion
