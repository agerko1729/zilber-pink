import ZilberPink.LegendreAbsoluteField

/-!
# The quadratic field as the eigenvalues of rational Hodge endomorphisms
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

theorem independent {s : ℂ} (h : s.im ≠ 0) {a b : ℚ} (he : (a:ℂ)*s+b = 0) : a = 0 ∧ b = 0 := by
  have hh := congrArg Complex.im he
  have ha : (a:ℝ)*s.im = 0 := by simpa [Complex.mul_im] using hh
  have hu : a = 0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right h)
  exact ⟨hu,by simpa [hu] using he⟩

theorem field_coordinates {x z : ℂ} (h : x ∈ exceptional) (hz : z ∈ cmField x) :
    ∃ a b : ℚ, z = (a:ℂ)*slope x+b := by
  have hx : x ∉ twice := by simp [twice,h.1,h.2.1]
  let K := cmField x
  let u : K := ⟨slope x,IntermediateField.subset_adjoin ℚ _ (mem_singleton _)⟩
  let v : Fin 2 → K := ![u,1]
  have hg (a : Fin 2 → ℚ) : ((∑ i, a i • v i : K) : ℂ) = (a 0:ℂ)*slope x + a 1 := by
    simp [Fin.sum_univ_two,v,u,Algebra.smul_def]
  have hi : LinearIndependent ℚ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he := hg a
    rw [ha] at he
    obtain ⟨h₀,h₁⟩ := independent (positive hx).ne' he.symm
    fin_cases i
    · exact h₀
    · exact h₁
  have ht := hi.span_eq_top_of_card_eq_finrank (by simp only [Fintype.card_fin,K,cmField_finrank h])
  let b := Module.Basis.mk hi ht.ge
  let t : K := ⟨z,hz⟩
  have he : ∑ i, b.repr t i • v i = t := by simpa only [b,Module.Basis.mk_apply] using b.sum_repr t
  exact ⟨b.repr t 0,b.repr t 1,(congrArg (fun q : K => (q:ℂ)) he.symm).trans (hg _)⟩

theorem end_injective {x : ℂ} (hx : x ∉ twice) {T U : Mat 2} (ht : Rational T) (hu : Rational U)
    (h : Matches T (slope x) (slope x)) (k : Matches U (slope x) (slope x))
    (he : deRhamMap x x T 0 0 = deRhamMap x x U 0 0) : T = U := by
  rw [eigenvalue hx h,eigenvalue hx k] at he
  have hv (i : Fin 2) : T i 0 * slope x + T i 1 = U i 0 * slope x + U i 1 := by
    fin_cases i
    · exact h.trans ((congrArg (slope x * ·) he).trans k.symm)
    · exact he
  ext i j
  obtain ⟨a,ha⟩ := ht.sub hu i 0
  obtain ⟨b,hb⟩ := ht.sub hu i 1
  have hz : (a:ℂ)*slope x+b = 0 := by
    rw [ha,hb,Matrix.sub_apply,Matrix.sub_apply]
    linear_combination hv i
  obtain ⟨rfl,rfl⟩ := independent (positive hx).ne' hz
  fin_cases j
  · exact sub_eq_zero.mp (ha.symm.trans Rat.cast_zero)
  · exact sub_eq_zero.mp (hb.symm.trans Rat.cast_zero)

theorem endomorphism_field {x z : ℂ} (h : x ∈ exceptional) :
    z ∈ cmField x ↔ ∃! T : Mat 2, Rational T ∧ Matches T (slope x) (slope x) ∧ deRhamMap x x T 0 0 = z := by
  have hx : x ∉ twice := by simp [twice,h.1,h.2.1]
  constructor
  · intro hz
    obtain ⟨a,b,he⟩ := field_coordinates h hz
    obtain ⟨c,d,hq⟩ := h.2.2
    change (slope x)^2 = (c:ℂ)*slope x+d at hq
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![a*c+b,a*d;a,b]
    let T := A.map (Rat.castHom ℂ)
    have ht : Rational T := fun i j => ⟨A i j,rfl⟩
    have hh : Matches T (slope x) (slope x) := by
      simp [T,A,Matches]
      linear_combination -(a:ℂ)*hq
    have hv : deRhamMap x x T 0 0 = z := by rw [eigenvalue hx hh,he]; rfl
    exact ⟨T,⟨ht,hh,hv⟩,fun U hu => end_injective hx hu.1 ht hu.2.1 hh (hu.2.2.trans hv.symm)⟩
  rintro ⟨T,⟨ht,hm,he⟩,_⟩
  obtain ⟨a,ha⟩ := ht 1 0
  obtain ⟨b,hb⟩ := ht 1 1
  rw [← he,eigenvalue hx hm,← ha,← hb]
  exact (cmField x).add_mem ((cmField x).mul_mem ((cmField x).algebraMap_mem a)
    (IntermediateField.subset_adjoin ℚ _ (mem_singleton _))) ((cmField x).algebraMap_mem b)

theorem periodMatch_iff_field_eq {x y : ℂ} (hx : x ∈ exceptional) (hy : y ∉ twice) :
    PeriodMatch x y ↔ cmField x = cmField y := by
  refine ⟨cmField_eq_of_match,fun he => ?_⟩
  have hh : slope y ∈ cmField x := by rw [he]; exact IntermediateField.subset_adjoin ℚ _ (mem_singleton _)
  obtain ⟨a,b,ht⟩ := field_coordinates hx hh
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![a,b;0,1]
  let T := A.map (Rat.castHom ℂ)
  have hr : Rational T := fun i j => ⟨A i j,rfl⟩
  have hm : Matches T (slope x) (slope y) := by simp [T,A,Matches,ht]
  obtain h₀ | ⟨e,he⟩ := hm.zero_or_iso (positive (by simp [twice,hx.1,hx.2.1])).ne' (positive hy).ne' hr
  · have h := congrArg (fun w : Mat 2 => w 1 1) h₀
    simp [T,A] at h
  exact ⟨e,he.symm ▸ hm⟩

end Absolute
end
end ZilberPink.Legendre
